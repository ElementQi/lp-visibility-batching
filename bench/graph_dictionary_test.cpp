// SPDX-License-Identifier: Apache-2.0
#include "../include/visibility/graph.hpp"
#include <cassert>
#include <random>

int main() {
    std::mt19937 rng(19);
    for (int seed = 0; seed < 500; ++seed) {
        int r = 1 + rng() % 5, d = 1 + rng() % 5;
        std::vector<std::vector<int>> exact(r, std::vector<int>(d));
        visibility::graph_detail::Matrix observed(r, std::vector<double>(d));
        double error = seed % 2 ? 0x1p-16 : 0.;
        // Include off-grid entries, rounded-away signs, error zero and equality at 1/3.
        const int den = seed % 3 ? 3 : (1 << 22);
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < d; ++j) {
                exact[i][j] = rng() % 3 ? int(rng() % 11) - 5 : 0;
                observed[i][j] = double(exact[i][j]) / den + (int(rng() % 3) - 1) * error;
            }
        auto bounds = visibility::graph_detail::DictionaryBounds(observed, error + 0x1p-50);
        auto labels = visibility::screen_graph(observed, error + 0x1p-50, 16);
        for (int side = 0; side < 2; ++side) {
            int k = side ? d : r;
            for (int mask = 1; mask < (1 << k); ++mask) {
                std::vector<int> witness(r + d);
                for (int i = 0; i < k; ++i)
                    if (mask & (1 << i)) {
                        witness[(side ? r : 0) + i] = den;
                        if (side) {
                            for (int h = 0; h < r; ++h)
                                witness[h] -= exact[h][i];
                        } else {
                            for (int h = 0; h < d; ++h)
                                witness[r + h] += exact[i][h];
                        }
                    }
                if (*std::min_element(witness.begin(), witness.end()) < 0)
                    continue;
                auto peak = *std::max_element(witness.begin(), witness.end());
                for (int i = 0; i < r + d; ++i) {
                    assert(visibility::detail::unit * witness[i] <=
                           bounds.upper[1 - side][i] * peak);
                    if (3 * witness[i] >= peak)
                        assert(labels[i] !=
                               (side ? visibility::Label::positive : visibility::Label::negative));
                }
            }
        }
    }
}
