// SPDX-License-Identifier: Apache-2.0
// Compare ordinary HiGHS to exact transport presolve on original continuous MPS objectives.
#include "../include/visibility/transport.hpp"
#include <gmpxx.h>
#include <interfaces/highs_c_api.h>
#include <chrono>
#include <cmath>
#include <iostream>
#include <memory>
#include <limits>

using Q = mpq_class;
using T = visibility::TransportQuotient<Q>;
using V = std::vector<double>;
struct Data {
    int m, n;
    double offset;
    std::vector<int> start, idx;
    V a, c, lo, hi, rl, ru;
};
struct Result {
    int status;
    double value;
    V x, y;
    int rows, cols;
};
using Handle = std::unique_ptr<void, decltype(&Highs_destroy)>;
Handle handle() {
    Handle h(Highs_create(), Highs_destroy);
    Highs_setBoolOptionValue(h.get(), "output_flag", 0);
    Highs_setIntOptionValue(h.get(), "threads", 1);
    return h;
}
Data read(const char *f) {
    auto h = handle();
    if (Highs_readModel(h.get(), f) < 0)
        throw std::runtime_error("read");
    int m = Highs_getNumRow(h.get()), n = Highs_getNumCol(h.get()), nz = Highs_getNumNz(h.get()),
        sense;
    if (Highs_getHessianNumNz(h.get()))
        throw std::invalid_argument("expected a linear objective");
    Data d{m, n, 0};
    d.start.resize(n + 1);
    d.idx.resize(nz);
    d.a.resize(nz);
    d.c.resize(n);
    d.lo.resize(n);
    d.hi.resize(n);
    d.rl.resize(m);
    d.ru.resize(m);
    if (Highs_getLp(h.get(), kHighsMatrixFormatColwise, &n, &m, &nz, &sense, &d.offset, d.c.data(),
                    d.lo.data(), d.hi.data(), d.rl.data(), d.ru.data(), d.start.data(),
                    d.idx.data(), d.a.data(), nullptr) < 0)
        throw std::runtime_error("get");
    d.start[n] = nz;
    auto finite = [](double v) { return std::isfinite(v); };
    if (!std::all_of(d.a.begin(), d.a.end(), finite) ||
        !std::all_of(d.c.begin(), d.c.end(), finite) || !finite(d.offset))
        throw std::invalid_argument("expected finite LP coefficients and offset");
    for (auto &v : d.c)
        v *= sense;
    d.offset *= sense;
    return d;
}
Result solve(const Data &d) {
    auto h = handle();
    if (Highs_passLp(h.get(), d.n, d.m, d.a.size(), kHighsMatrixFormatColwise,
                     kHighsObjSenseMinimize, d.offset, d.c.data(), d.lo.data(), d.hi.data(),
                     d.rl.data(), d.ru.data(), d.start.data(), d.idx.data(), d.a.data()) < 0 ||
        Highs_run(h.get()) < 0)
        throw std::runtime_error("solve");
    Result r{int(Highs_getModelStatus(h.get())),
             Highs_getObjectiveValue(h.get()),
             V(d.n),
             V(d.m),
             d.m,
             d.n};
    if (r.status == kHighsModelStatusOptimal)
        Highs_getSolution(h.get(), r.x.data(), nullptr, nullptr, r.y.data());
    return r;
}
Result reduced(const Data &d) {
    auto handle_inf = handle();
    double inf = Highs_getInfinity(handle_inf.get());
    T::Vector b(d.m), cost;
    T::Matrix cols;
    V lo, hi, shift(d.n);
    std::vector<std::pair<int, int>> mapping;
    std::vector<bool> eligible;
    for (int i = 0; i < d.m; ++i)
        if (d.rl[i] == d.ru[i])
            b[i] = d.rl[i];
    Q offset = d.offset;
    for (int j = 0; j < d.n; ++j) {
        bool arc = d.start[j + 1] - d.start[j] == 2 && (d.hi[j] >= inf || d.lo[j] <= -inf);
        int sign = arc && d.hi[j] < inf ? -1 : 1;
        bool free = arc && d.lo[j] <= -inf && d.hi[j] >= inf;
        if (arc && !free)
            shift[j] = sign > 0 ? d.lo[j] : d.hi[j];
        offset += Q(shift[j]) * d.c[j];
        for (int h = 0; h < (free ? 2 : 1); ++h) {
            int dir = h ? -sign : sign;
            T::Column col;
            for (int t = d.start[j]; t < d.start[j + 1]; ++t) {
                col.push_back({d.idx[t], Q(d.a[t]) * dir});
                if (!h)
                    b[d.idx[t]] -= Q(d.a[t]) * shift[j];
            }
            std::sort(col.begin(), col.end());
            cols.push_back(std::move(col));
            cost.emplace_back(dir * d.c[j]);
            lo.push_back(arc ? 0 : d.lo[j]);
            hi.push_back(arc ? inf : d.hi[j]);
            mapping.push_back({j, dir});
            eligible.push_back(arc);
        }
    }
    for (int i = 0; i < d.m; ++i)
        if (d.rl[i] != d.ru[i]) {
            cols.push_back({{size_t(i), -1}});
            cost.emplace_back(0);
            eligible.push_back(false);
            lo.push_back(d.rl[i]);
            hi.push_back(d.ru[i]);
        }
    T q(d.m, std::move(cols), cost, eligible);
    Data k{int(q.rows()), int(q.kept.size()), Q(offset + q.objective_offset(b)).get_d()};
    for (const auto &x : q.rhs(b))
        k.rl.push_back(x.get_d());
    k.ru = k.rl;
    for (size_t j = 0; j < q.kept.size(); ++j) {
        k.start.push_back(k.idx.size());
        for (const auto &[i, a] : q.columns[j]) {
            k.idx.push_back(i);
            k.a.push_back(a.get_d());
        }
        k.c.push_back(q.cost[j].get_d());
        k.lo.push_back(lo[q.kept[j]]);
        k.hi.push_back(hi[q.kept[j]]);
    }
    k.start.push_back(k.idx.size());
    auto sol = solve(k);
    if (sol.status == kHighsModelStatusOptimal) {
        auto restored = q.primal(b, T::Vector(sol.x.begin(), sol.x.end()));
        auto y = q.dual(T::Vector(sol.y.begin(), sol.y.end()));
        sol.x = shift;
        for (size_t l = 0; l < mapping.size(); ++l) {
            auto [j, dir] = mapping[l];
            sol.x[j] += dir * restored[l].get_d();
        }
        sol.y.clear();
        for (auto &v : y)
            sol.y.push_back(v.get_d());
    }
    return sol;
}
static double check(const Data &d, const Result &r) {
    V act(d.m), mag(d.m, 1);
    double worst = 0, value = d.offset, sum = 1 + std::abs(d.offset);
    auto bound = [&](double v, double l, double u, double scale) {
        worst = std::max({worst, (l - v) / scale, (v - u) / scale});
    };
    for (int j = 0; j < d.n; ++j) {
        double rc = d.c[j], den = 1 + std::abs(rc);
        for (int k = d.start[j]; k < d.start[j + 1]; ++k) {
            int i = d.idx[k];
            double v = d.a[k] * r.x[j];
            act[i] += v;
            mag[i] += std::abs(v);
            rc -= d.a[k] * r.y[i];
            den += std::abs(d.a[k] * r.y[i]);
        }
        double tol = 1e-7 * (1 + std::abs(r.x[j]));
        if (r.x[j] > d.lo[j] + tol)
            worst = std::max(worst, rc / den);
        if (r.x[j] < d.hi[j] - tol)
            worst = std::max(worst, -rc / den);
        bound(r.x[j], d.lo[j], d.hi[j], 1 + std::abs(r.x[j]));
        value += r.x[j] * d.c[j];
        sum += std::abs(r.x[j] * d.c[j]);
    }
    for (int i = 0; i < d.m; ++i) {
        bound(act[i], d.rl[i], d.ru[i], mag[i]);
        double tol = 1e-7 * mag[i];
        if (act[i] > d.rl[i] + tol)
            worst = std::max(worst, r.y[i] / (1 + std::abs(r.y[i])));
        if (act[i] < d.ru[i] - tol)
            worst = std::max(worst, -r.y[i] / (1 + std::abs(r.y[i])));
    }
    return std::max(worst, std::abs(value - r.value) / sum);
}
int main(int argc, char **argv) {
    if (argc < 2) {
        std::cerr << "usage: transport-mps MODEL.mps [MODEL.mps ...]\n";
        return 2;
    }
    std::cout << "file,rep,mode,status,rows,cols,objective,ms,kkt_error\n";
    std::cout.precision(15);
    for (int file = 1; file < argc; ++file) {
        auto d = read(argv[file]);
        auto reference = solve(d);
        for (int rep = -1; rep < 7; ++rep)
            for (int arm = 0; arm < 2; ++arm) {
                bool contract = (rep + 1 + arm) % 2;
                auto start = std::chrono::steady_clock::now();
                auto r = contract ? reduced(d) : solve(d);
                double ms = std::chrono::duration<double, std::milli>(
                                std::chrono::steady_clock::now() - start)
                                .count();
                double error = r.status == kHighsModelStatusOptimal ? check(d, r) : 0;
                if (r.status != reference.status ||
                    (r.status == kHighsModelStatusOptimal &&
                     (error > 1e-7 || std::abs(r.value - reference.value) >
                                          1e-7 * (1 + std::abs(reference.value)))))
                    throw std::runtime_error("original status, objective, or KKT check failed");
                if (r.status != kHighsModelStatusOptimal)
                    r.value = error = std::numeric_limits<double>::quiet_NaN();
                if (rep >= 0)
                    std::cout << argv[file] << ',' << rep << ','
                              << (contract ? "contract" : "direct") << ',' << r.status << ','
                              << r.rows << ',' << r.cols << ',' << r.value << ',' << ms << ','
                              << error << std::endl;
            }
    }
}
