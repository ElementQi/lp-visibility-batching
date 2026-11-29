// SPDX-License-Identifier: Apache-2.0
// Original-objective control. Requires GMP C++ and HiGHS.
#include "../include/visibility/transport.hpp"
#include <interfaces/highs_c_api.h>
#include <gmpxx.h>
#include <chrono>
#include <iostream>
#include <memory>
#include <random>

using Q = mpq_class;
using Quotient = visibility::TransportQuotient<Q>;
using Matrix = Quotient::Matrix;
using Vector = Quotient::Vector;
struct Problem {
    Matrix columns;
    Vector cost, rhs;
};

static Problem fixture(int length, int groups) {
    std::mt19937 rng(17);
    size_t m = length * groups;
    Vector scale(m), price(m);
    for (size_t i = 0; i < m; ++i) {
        scale[i] = 1u << (rng() % 4);
        price[i] = int(rng() % 9) - 4;
    }
    Problem lp;
    lp.rhs.resize(m);
    auto insert = [&](Quotient::Column col, int reduced_cost) {
        std::sort(col.begin(), col.end());
        Q c = reduced_cost;
        for (auto &[i, a] : col) {
            a /= scale[i];
            c += a * price[i];
        }
        lp.cost.push_back(c);
        lp.columns.push_back(std::move(col));
    };
    for (int g = 0; g < groups; ++g) {
        size_t root = g * length;
        for (int step : {1, 3, 7})
            for (int i = 0; i < length; ++i)
                insert({{root + i, -1}, {root + (i + step) % length, 1}}, 0);
        for (int i = 1; i < length; ++i) {
            int flow = int(rng() % 7) - 3;
            lp.rhs[root + i] = flow / scale[root + i];
            lp.rhs[root] -= flow / scale[root];
        }
        lp.rhs[root] += (g + 1) / scale[root];
        insert({{root, 1}}, 1);
    }
    for (int j = 0; j < 2 * groups; ++j) {
        Quotient::Column col;
        for (int k = 0; k < 3; ++k)
            col.push_back({((j + k) % groups) * length + rng() % length, 1});
        insert(col, 4);
    }
    return lp;
}

struct Solution {
    Vector x, y;
};
struct NativeLP {
    std::vector<HighsInt> start, index;
    std::vector<double> values, c, b, lo, hi;

    NativeLP(const Matrix &matrix, const Vector &cost, const Vector &rhs)
        : start(cost.size()), c(cost.size()), b(rhs.size()), lo(cost.size()),
          hi(cost.size(), 1e30) {
        for (size_t j = 0; j < c.size(); ++j) {
            start[j] = index.size();
            for (const auto &[i, a] : matrix[j]) {
                index.push_back(i);
                values.push_back(a.get_d());
            }
            c[j] = cost[j].get_d();
        }
        for (size_t i = 0; i < b.size(); ++i)
            b[i] = rhs[i].get_d();
    }

    Solution solve() const {
        std::unique_ptr<void, decltype(&Highs_destroy)> h(Highs_create(), Highs_destroy);
        Highs_setBoolOptionValue(h.get(), "output_flag", 0);
        Highs_setIntOptionValue(h.get(), "threads", 1);
        const size_t n = c.size(), m = b.size();
        std::vector<double> x(n), y(m);
        if (Highs_passLp(h.get(), n, m, values.size(), kHighsMatrixFormatColwise,
                         kHighsObjSenseMinimize, 0, c.data(), lo.data(), hi.data(), b.data(),
                         b.data(), start.data(), index.data(), values.data()) < 0 ||
            Highs_run(h.get()) < 0 || Highs_getModelStatus(h.get()) != kHighsModelStatusOptimal ||
            Highs_getSolution(h.get(), x.data(), nullptr, nullptr, y.data()) < 0)
            throw std::runtime_error("HiGHS did not return an optimum");
        return {Vector(x.begin(), x.end()), Vector(y.begin(), y.end())};
    }
};

static void verify(const Problem &lp, const Solution &sol) {
    Vector activity(lp.rhs.size());
    Q primal = 0, dual = 0;
    for (size_t j = 0; j < lp.cost.size(); ++j) {
        Q slack = lp.cost[j];
        for (const auto &[i, a] : lp.columns[j]) {
            activity[i] += a * sol.x[j];
            slack -= a * sol.y[i];
        }
        if (slack < 0 || sol.x[j] < 0)
            throw std::runtime_error("invalid original sign");
        primal += lp.cost[j] * sol.x[j];
    }
    for (size_t i = 0; i < lp.rhs.size(); ++i)
        dual += lp.rhs[i] * sol.y[i];
    if (primal != dual || activity != lp.rhs)
        throw std::runtime_error("invalid original certificate");
}

int main() {
    std::cout << "block_length,rows,cols,rep,mode,reduced_rows,reduced_cols,ms\n";
    for (int length : {12, 60, 240, 960}) {
        auto lp = fixture(length, 6);
        NativeLP prepared(lp.columns, lp.cost, lp.rhs);
        for (int rep = -1; rep < 7; ++rep)
            for (int arm = 0; arm < 3; ++arm) {
                int mode = (rep + 1 + arm) % 3;
                auto start = std::chrono::steady_clock::now();
                Solution sol;
                size_t rows = lp.rhs.size(), cols = lp.columns.size();
                if (mode == 2) {
                    Quotient q(rows, lp.columns, lp.cost);
                    auto small = NativeLP(q.columns, q.cost, q.rhs(lp.rhs)).solve();
                    sol = {q.primal(lp.rhs, small.x), q.dual(small.y)};
                    rows = q.rows();
                    cols = q.kept.size();
                } else
                    sol = mode == 0 ? prepared.solve()
                                    : NativeLP(lp.columns, lp.cost, lp.rhs).solve();
                double ms = std::chrono::duration<double, std::milli>(
                                std::chrono::steady_clock::now() - start)
                                .count();
                verify(lp, sol);
                if (rep >= 0)
                    std::cout << length << ',' << lp.rhs.size() << ',' << lp.cost.size() << ','
                              << rep << ','
                              << (mode == 2   ? "contract"
                                  : mode == 0 ? "prepared"
                                              : "direct")
                              << ',' << rows << ',' << cols << ',' << ms << std::endl;
            }
    }
}
