// SPDX-License-Identifier: Apache-2.0
#include "../include/visibility/transport.hpp"
#include <gmpxx.h>
#include <cassert>
#include <random>

using Q = mpq_class;
using T = visibility::TransportQuotient<Q>;
using V = T::Vector;
using Matrix = T::Matrix;

static V multiply(const Matrix &a, const V &x, size_t m) {
    V b(m);
    for (size_t j = 0; j < a.size(); ++j)
        for (const auto &[i, t] : a[j])
            b[i] += t * x[j];
    return b;
}
static Q dot(const V &a, const V &b) {
    Q s = 0;
    for (size_t i = 0; i < a.size(); ++i)
        s += a[i] * b[i];
    return s;
}
static V transpose(const Matrix &a, const V &y) {
    V v(a.size());
    for (size_t j = 0; j < a.size(); ++j)
        for (const auto &[i, t] : a[j])
            v[j] += t * y[i];
    return v;
}
int main() {
    std::mt19937 rng(123);
    for (int seed = 0; seed < 150; ++seed) {
        size_t n = 3 + rng() % 11;
        V s(n), p(n);
        for (size_t i = 0; i < n; ++i) {
            s[i] = Q(int(rng() % 9 + 1), int(rng() % 9 + 1));
            s[i].canonicalize();
            if (rng() % 2)
                s[i] = -s[i];
            p[i] = int(rng() % 15) - 7;
        }
        Matrix a;
        V c, x;
        for (size_t i = 0; i < n; ++i) {
            auto k = (i + 1) % n;
            Q mass = 1 + rng() % 7;
            T::Column arc = {{i, -mass / s[i]}, {k, mass / s[k]}};
            std::sort(arc.begin(), arc.end());
            a.push_back(arc);
            c.push_back(mass * (p[k] / s[k] - p[i] / s[i]));
            x.emplace_back(int(rng() % 7));
        }
        a.push_back({{0, 1}, {1, 2}, {2, -5}});
        c.push_back(p[0] + 2 * p[1] - 5 * p[2]);
        x.push_back(3);
        a.push_back({});
        c.push_back(-1);
        x.push_back(0);
        auto b = multiply(a, x, n);
        T q(n, a, c);
        assert(q.rows() == 1 && q.kept.size() == 2);
        V retained = {3, 0};
        auto lifted = q.primal(b, retained);
        assert(multiply(a, lifted, n) == b && *std::min_element(lifted.begin(), lifted.end()) >= 0);
        assert(dot(c, lifted) == q.objective_offset(b) + dot(q.cost, retained));
        auto ray = q.primal(V(n), {0, 1});
        assert(multiply(a, ray, n) == V(n) && dot(c, ray) < 0);
        assert(*std::min_element(ray.begin(), ray.end()) >= 0);
        auto full_price = q.dual({7});
        V lhs = transpose(a, full_price);
        auto small = transpose(q.columns, {7});
        for (size_t j = 0; j < n; ++j)
            assert(lhs[j] == c[j]);
        for (size_t k = 0; k < q.kept.size(); ++k)
            assert(c[q.kept[k]] - lhs[q.kept[k]] == q.cost[k] - small[k]);
        // A single inconsistent cost, gain, or capacity breaks this isolated cycle.
        Q tiny(1, mpz_class(1) << 70);
        c[0] += tiny;
        assert(T(n, a, c).rows() == n);
        c[0] -= tiny;
        auto changed = a;
        changed[0][0].second *= 2;
        assert(T(n, changed, c).rows() == n);
        std::vector<bool> allowed(a.size(), true);
        allowed[0] = false;
        assert(T(n, a, c, allowed).rows() == n);
    }
    Matrix a = {{{0, -1}, {1, 1}}, {{0, 1}, {1, -1}}, {{1, -1}, {2, 1}}, {{2, 1}}};
    V c = {2, -2, 3, 5};
    T q(3, a, c);
    assert(q.rows() == 2 && q.kept.size() == 2);
    V b = {0, 0, -1};
    auto br = q.rhs(b);
    V cert(q.rows());
    for (size_t i = 0; i < br.size(); ++i)
        if (br[i] < 0)
            cert[i] = 1;
    auto y = q.dual(cert, false);
    auto prices = transpose(a, y);
    assert(*std::min_element(prices.begin(), prices.end()) >= 0 && dot(y, b) < 0);
    // An improving ray crosses three rows and needs actual internal flow.
    Matrix cycle = {
        {{0, -1}, {1, 1}}, {{1, -1}, {2, 1}}, {{0, 1}, {2, -1}}, {{0, 2}, {1, -1}, {2, -1}}};
    V objective = {0, 0, 0, -1};
    T recession(3, cycle, objective);
    auto direction = recession.primal(V(3), {1});
    assert(multiply(cycle, direction, 3) == V(3) && dot(objective, direction) == -1);
    assert(*std::min_element(direction.begin(), direction.end()) >= 0);
    // The retained variable may have a general interval if it was protected.
    T mixed(3, cycle, objective, {true, true, true, false});
    auto negative = mixed.primal({2, -1, -1}, {-2});
    assert(negative.back() == -2 && multiply(cycle, negative, 3) == V({2, -1, -1}));
    T empty(0, {{}}, {-1});
    assert(empty.primal({}, {1}) == V{1});
    bool rejected = false;
    try {
        T invalid(1, {{{0, 0}}}, {1});
    } catch (const std::invalid_argument &) {
        rejected = true;
    }
    assert(rejected);
}
