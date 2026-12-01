// SPDX-License-Identifier: Apache-2.0
#include "../include/visibility/optimal.hpp"
#include <cassert>
#include <random>

namespace op = visibility::optimal;
using S = op::Status;

int main() {
    // Minimize x - 2z with 1 <= 3x + z <= 7, x free, 0 <= z <= 2.
    op::Model ranged{{{{0, 3}, {1, 1}}}, {{1, 7}}, {{{}, {}}, {0, 2}}};
    auto answer = op::recover(ranged, {1, -2}, {S::lower}, {S::basic, S::upper});
    assert(answer && answer->objective == op::Q(-13, 3) &&
           answer->row_prices[0] == op::Q(1, 3));
    assert(!op::recover(ranged, {1, -2}, {S::upper}, {S::basic, S::upper}));
    assert(!op::replay(ranged, {1, -2}, answer->point, {0}));
    assert(!op::recover(ranged, {1, -2}, {S::basic}, {S::lower, S::upper}));
    assert(op::recover({{}, {}, {{{}, {}}}, }, {0}, {}, {S::zero}));
    assert(!op::recover({{{}}, {{1, 1}}, {{0, {}}}}, {0}, {S::lower}, {S::basic}));
    assert(!op::recover(ranged, {1, -2}, {S::basic}, {S::basic, S::basic}));

    op::Model singular{{{{0, 1}, {1, 2}}, {{0, 2}, {1, 4}}},
                       {{1, 1}, {2, 2}},
                       {{{}, {}}, {{}, {}}}};
    assert(!op::recover(singular, {1, 0}, {S::lower, S::lower}, {S::basic, S::basic}));

    op::Model degenerate{{{{0, 1}}, {{0, 2}}}, {{0, 0}, {0, 0}}, {{0, {}}}};
    assert(op::recover(degenerate, {1}, {S::lower, S::basic}, {S::basic}));
    assert(!op::replay(degenerate, {1}, {1}, {0, 0}));

    // Plant complementary points/prices, permute pivots, then try a suboptimal cost.
    std::mt19937 rng(981);
    for (int trial = 0; trial < 200; ++trial) {
        int n = 1 + int(rng() % 9);
        op::Model lp;
        std::vector<op::Q> x(n), y(n), c(n);
        std::vector<op::Index> perm(n);
        for (int j = 0; j < n; ++j) {
            perm[j] = j;
            x[j] = op::Q(1 + rng() % 11, 13);
            y[j] = op::Q(int(rng() % 15) - 7, 11);
            y[j].canonicalize();
        }
        std::shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) {
            op::Row row;
            op::Q activity = 0;
            for (int k = i; k < n; ++k) {
                op::Q a = k == i ? 1 : int(rng() % 9) - 4;
                if (a != 0)
                    row[perm[k]] = a;
                activity += a * x[perm[k]];
                c[perm[k]] += y[i] * a;
            }
            lp.rows.push_back(row);
            lp.row_bounds.push_back({activity, activity});
            lp.column_bounds.push_back({{}, {}});
        }
        auto pair = op::recover(lp, c, std::vector<S>(n, S::lower),
                                std::vector<S>(n, S::basic));
        assert(pair && pair->point == x && pair->row_prices == y);
        c[0] += 1;
        assert(!op::replay(lp, c, x, y));
    }
}
