// SPDX-License-Identifier: Apache-2.0
#pragma once

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <gmpxx.h>
#include <map>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace visibility::farkas {

using Q = mpq_class;
using Index = std::size_t;
using Row = std::map<Index, Q>;

struct Interval {
    std::optional<Q> lower, upper;
    const std::optional<Q>& endpoint(const Q& price) const {
        return price < 0 ? upper : lower;
    }
};

struct Model {
    std::vector<Row> rows;
    std::vector<Interval> row_bounds, column_bounds;
};

struct Certificate {
    Row row_prices, column_prices;
    Q margin;
};

namespace detail {
inline void add(Row& row, Index index, const Q& value) {
    if (value == 0) return;
    auto it = row.try_emplace(index, 0).first;
    it->second += value;
    if (it->second == 0) row.erase(it);
}

inline Row column_prices(const Model& model, const Row& prices) {
    Row reduced;
    for (const auto& [i, price] : prices)
        for (const auto& [j, value] : model.rows.at(i))
            add(reduced, j, -price * value);
    return reduced;
}

inline bool charge(const Row& prices, const std::vector<Interval>& bounds, Q& margin) {
    for (const auto& [i, price] : prices) {
        if (price == 0) continue;
        const auto& bound = bounds.at(i).endpoint(price);
        if (!bound) return false;
        margin += price * *bound;
    }
    return true;
}

// Exact homogeneous echelon system. Nonpivot coordinates retain the proposal.
class Face {
    std::map<Index, Row> pivots_;
public:
    void insert(Row row) {
        while (!row.empty()) {
            auto it = row.begin();
            Index pivot = it->first;
            Q scale = it->second;
            row.erase(it);
            auto found = pivots_.find(pivot);
            if (found == pivots_.end()) {
                for (auto& entry : row) entry.second /= scale;
                pivots_.emplace(pivot, std::move(row));
                return;
            }
            for (const auto& [k, a] : found->second) add(row, k, -scale*a);
        }
    }
    void project(std::vector<Q>& x) const {
        for (auto it = pivots_.rbegin(); it != pivots_.rend(); ++it) {
            Q value = 0;
            for (const auto& [j, a] : it->second) value -= a*x[j];
            x[it->first] = std::move(value);
        }
    }
};
} // namespace detail

// Verify a sparse row proposal directly against D=[A;I]. The completed
// column prices are -transpose(A)*y. Nonzero prices require finite endpoints.
inline std::optional<Certificate> replay(const Model& model, const Row& prices) {
    if (model.rows.size() != model.row_bounds.size())
        throw std::invalid_argument("row bounds have the wrong dimension");
    Row reduced = detail::column_prices(model, prices);
    Q margin = 0;
    if (detail::charge(prices, model.row_bounds, margin) &&
        detail::charge(reduced, model.column_bounds, margin) && margin > 0)
        return Certificate{prices, std::move(reduced), std::move(margin)};
    return std::nullopt;
}

// Restrict to supplied row support and force the supplied column prices to
// zero. Nonpivot row coordinates keep their exact input values. Trying both
// orientations makes a one-dimensional certificate face scale-independent.
inline std::optional<Certificate> repair_face(const Model& model, const Row& anchor,
                                             const std::vector<Index>& zero_columns) {
    std::map<Index, Row> equations;
    for (Index j : zero_columns) {
        if (j >= model.column_bounds.size()) throw std::out_of_range("column index");
        equations.try_emplace(j);
    }
    std::vector<Q> y;
    for (const auto& [i, price] : anchor) {
        Index slot = y.size();
        y.push_back(price);
        for (const auto& [j, a] : model.rows.at(i)) {
            auto it = equations.find(j);
            if (a != 0 && it != equations.end()) it->second.emplace(slot, a);
        }
    }
    detail::Face face;
    for (auto& entry : equations) face.insert(std::move(entry.second));
    face.project(y);
    Row result;
    Index slot = 0;
    for (const auto& entry : anchor) {
        if (y[slot] != 0) result.emplace(entry.first, y[slot]);
        ++slot;
    }
    if (auto proof = replay(model, result)) return proof;
    for (auto& entry : result) entry.second = -entry.second;
    return replay(model, result);
}

// Try exact face restrictions on the supplied row support. No LP solver is
// required. Missing endpoints mean infinity. A missing result is inconclusive.
inline std::optional<Certificate> repair(const Model& model, const std::vector<double>& ray) {
    if (ray.size() != model.rows.size() || ray.size() != model.row_bounds.size())
        throw std::invalid_argument("ray and row bounds must match the matrix");
    Row raw;
    std::vector<Index> order;
    for (Index i = 0; i < ray.size(); ++i) {
        if (!std::isfinite(ray[i])) throw std::invalid_argument("nonfinite ray entry");
        if (ray[i] != 0) {
            raw.emplace(i, Q(ray[i]));
            order.push_back(i);
        }
    }
    if (auto proof = replay(model, raw)) return proof;
    if (order.empty()) return std::nullopt;

    for (bool adaptive : {false, true}) {
        if (adaptive)
            std::stable_sort(order.begin(), order.end(), [&](Index i, Index j) {
                return std::abs(ray[i]) < std::abs(ray[j]);
            });
        Index n = model.column_bounds.size();
        std::vector<Row> equations(n);
        std::vector<double> mass(n), sum(n);
        std::vector<Q> anchor;
        for (Index slot = 0; slot < order.size(); ++slot) {
            Index i = order[slot];
            anchor.emplace_back(raw.at(i));
            for (const auto& [j, a] : model.rows[i]) {
                if (j >= n) throw std::out_of_range("column index");
                if (a == 0) continue;
                equations[j].emplace(slot, a);
                double term = ray[i]*a.get_d();
                sum[j] += term;
                mass[j] += std::abs(term);
            }
        }
        std::vector<double> thresholds = adaptive ? std::vector<double>{1e-12, 1e-8, 1e-5}
                                                  : std::vector<double>{0, 1e-12, 1e-8};
        for (double tolerance : thresholds) {
            detail::Face face;
            for (Index j = 0; j < n; ++j) {
                const auto& b = model.column_bounds[j];
                bool free = !b.lower && !b.upper;
                bool one_sided = b.lower.has_value() != b.upper.has_value();
                if (free || (one_sided && std::abs(sum[j]) <= tolerance*mass[j]))
                    face.insert(equations[j]);
            }
            for (int round = 0; round < (adaptive ? 8 : 1); ++round) {
                auto projected = anchor;
                face.project(projected);
                Row y;
                for (Index k = 0; k < order.size(); ++k)
                    if (projected[k] != 0) y.emplace(order[k], projected[k]);
                if (auto proof = replay(model, y)) return proof;
                if (!adaptive) break;
                bool changed = false;
                for (Index k = 0; k < order.size(); ++k) {
                    if (projected[k] != 0 && !model.row_bounds[order[k]].endpoint(projected[k])) {
                        face.insert({{k, 1}});
                        changed = true;
                    }
                }
                for (const auto& [j, price] : detail::column_prices(model, y)) {
                    if (!model.column_bounds[j].endpoint(price)) {
                        face.insert(equations[j]);
                        changed = true;
                    }
                }
                if (!changed) break;
            }
        }
    }
    return std::nullopt;
}

} // namespace visibility::farkas
