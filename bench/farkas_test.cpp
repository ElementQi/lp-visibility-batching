// SPDX-License-Identifier: Apache-2.0
#include "../include/visibility/farkas.hpp"
#include <cassert>
#include <limits>

namespace fk = visibility::farkas;

int main() {
    // 3x >= 1 and 7x <= 0. The free x requires exact cancellation.
    fk::Model lp{{{{0, 3}}, {{0, 7}}}, {{1, {}}, {{}, 0}}, {{{}, {}}}};
    std::vector<double> ray{1.0, -3.0 / 7};
    assert(!fk::replay(lp, {{0, 1}, {1, fk::Q(ray[1])}}));
    auto proof = fk::repair(lp, ray);
    assert(proof && proof->margin > 0 && proof->column_prices.empty());
    assert(3 * proof->row_prices.at(0) + 7 * proof->row_prices.at(1) == 0);
    auto reversed = fk::repair_face(lp, {{0, -5}, {1, 2}}, {0});
    assert(reversed && reversed->margin > 0 && reversed->column_prices.empty());

    // x = 0 is a witness after changing the first side.
    lp.row_bounds[0].lower = 0;
    assert(!fk::repair(lp, ray));

    // Pin x <= 1. The column multiplier supplies the opposing endpoint.
    fk::Model box{{{{0, 1}}}, {{2, {}}}, {{{}, 1}}};
    auto raw = fk::repair(box, {1});
    assert(raw && raw->margin == 1 && raw->column_prices.at(0) == -1);
    assert(!fk::repair(box, {0}));
    try {
        fk::repair(box, {std::numeric_limits<double>::quiet_NaN()});
        return 1;
    } catch (const std::invalid_argument &) {
    }
}
