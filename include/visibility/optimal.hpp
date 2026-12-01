// SPDX-License-Identifier: Apache-2.0
#pragma once
#include "farkas.hpp"
#include <set>

namespace visibility::optimal {

using farkas::Index;
using farkas::Interval;
using farkas::Model;
using farkas::Q;
using farkas::Row;

enum class Status { basic, lower, upper, zero };

struct Certificate {
    std::vector<Q> point, row_prices, reduced_costs;
    Q objective;
};

namespace detail {

inline void validate(const Model &model, const std::vector<Q> &cost) {
    if (model.rows.size() != model.row_bounds.size() || cost.size() != model.column_bounds.size())
        throw std::invalid_argument("model dimension mismatch");
    for (const auto &row : model.rows)
        if (!row.empty() && row.rbegin()->first >= cost.size())
            throw std::invalid_argument("column index outside model");
}

inline bool supported(const Interval &bounds, const Q &value, const Q &price) {
    if ((bounds.lower && value < *bounds.lower) || (bounds.upper && value > *bounds.upper))
        return false;
    if (price == 0)
        return true;
    const auto &end = bounds.endpoint(price);
    return end && value == *end;
}

inline std::optional<Q> assigned(const Interval &bounds, Status status) {
    switch (status) {
    case Status::lower:
        return bounds.lower;
    case Status::upper:
        return bounds.upper;
    case Status::zero:
        return Q(0);
    default:
        throw std::invalid_argument("invalid nonbasic status");
    }
}

// Solve Bx=h and B^T y=c using the same row operations in reverse for the adjoint.
inline bool solve_pair(std::vector<Row> &rows, std::vector<Q> &h, std::vector<Q> &c,
                       std::vector<Q> &x, std::vector<Q> &y) {
    const Index n = rows.size();
    std::vector<std::set<Index>> incidence(n);
    for (Index i = 0; i < n; ++i)
        for (const auto &entry : rows[i])
            incidence[entry.first].insert(i);
    std::vector<Index> pivots;
    std::vector<Row> multipliers(n);
    for (Index j = 0; j < n; ++j) {
        if (incidence[j].empty())
            return false;
        Index p = *std::min_element(
            incidence[j].begin(), incidence[j].end(),
            [&](Index i, Index k) { return rows[i].size() < rows[k].size(); });
        pivots.push_back(p);
        for (const auto &entry : rows[p])
            incidence[entry.first].erase(p);
        const auto targets = incidence[j];
        for (Index i : targets) {
            Q rate = rows[i].at(j) / rows[p].at(j);
            multipliers[p][i] = rate;
            h[i] -= rate * h[p];
            for (const auto &[k, a] : rows[p]) {
                farkas::detail::add(rows[i], k, -rate * a);
                if (rows[i].count(k))
                    incidence[k].insert(i);
                else
                    incidence[k].erase(i);
            }
        }
        y[p] = c[j] / rows[p].at(j);
        for (const auto &[k, a] : rows[p])
            if (k != j)
                c[k] -= y[p] * a;
    }
    for (Index end = n; end > 0; --end) {
        Index j = end - 1, p = pivots[j];
        Q value = h[p];
        for (const auto &[k, a] : rows[p])
            if (k != j)
                value -= a * x[k];
        x[j] = value / rows[p].at(j);
        for (const auto &[i, rate] : multipliers[p])
            y[p] -= rate * y[i];
    }
    return true;
}

} // namespace detail

inline std::optional<Certificate> replay(const Model &model, const std::vector<Q> &cost,
                                         const std::vector<Q> &point,
                                         const std::vector<Q> &prices) {
    detail::validate(model, cost);
    if (point.size() != cost.size() || prices.size() != model.rows.size())
        throw std::invalid_argument("certificate dimension mismatch");
    std::vector<Q> reduced = cost;
    for (Index i = 0; i < prices.size(); ++i) {
        Q activity = 0;
        for (const auto &[j, a] : model.rows[i]) {
            activity += a * point[j];
            reduced[j] -= a * prices[i];
        }
        if (!detail::supported(model.row_bounds[i], activity, prices[i]))
            return {};
    }
    Q value = 0;
    for (Index j = 0; j < cost.size(); ++j) {
        if (!detail::supported(model.column_bounds[j], point[j], reduced[j]))
            return {};
        value += cost[j] * point[j];
    }
    return Certificate{point, prices, std::move(reduced), value};
}

inline std::optional<Certificate> recover(const Model &model, const std::vector<Q> &cost,
                                          const std::vector<Status> &row_status,
                                          const std::vector<Status> &column_status) {
    detail::validate(model, cost);
    if (row_status.size() != model.rows.size() || column_status.size() != cost.size())
        throw std::invalid_argument("basis status dimension mismatch");
    std::vector<Index> active, basic, local(cost.size(), cost.size());
    std::vector<Q> point(cost.size()), prices(row_status.size());
    for (Index j = 0; j < cost.size(); ++j) {
        if (column_status[j] == Status::basic) {
            local[j] = basic.size();
            basic.push_back(j);
        } else {
            auto value = detail::assigned(model.column_bounds[j], column_status[j]);
            if (!value)
                return {};
            point[j] = *value;
        }
    }
    for (Index i = 0; i < row_status.size(); ++i)
        if (row_status[i] != Status::basic)
            active.push_back(i);
    const Index n = basic.size();
    if (active.size() != n)
        return {};
    std::vector<Row> B(n);
    std::vector<Q> h(n), c(n), x(n), y(n);
    for (Index k = 0; k < n; ++k) {
        Index i = active[k];
        auto value = detail::assigned(model.row_bounds[i], row_status[i]);
        if (!value)
            return {};
        h[k] = *value;
        c[k] = cost[basic[k]];
        for (const auto &[j, a] : model.rows[i]) {
            if (local[j] == cost.size())
                h[k] -= a * point[j];
            else if (a != 0)
                B[k][local[j]] = a;
        }
    }
    if (!detail::solve_pair(B, h, c, x, y))
        return {};
    for (Index k = 0; k < n; ++k) {
        point[basic[k]] = x[k];
        prices[active[k]] = y[k];
    }
    return replay(model, cost, point, prices);
}

} // namespace visibility::optimal
