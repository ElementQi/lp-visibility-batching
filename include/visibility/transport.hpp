// SPDX-License-Identifier: Apache-2.0
#pragma once

#include <algorithm>
#include <cstddef>
#include <map>
#include <stdexcept>
#include <utility>
#include <type_traits>
#include <vector>

namespace visibility {

// Minimize c*x subject to A*x=b, x>=0. Q must implement exact rational
// arithmetic. Sparse columns list strictly increasing row indices. An optional
// eligibility mask restricts contracted variables to verified [0,+infinity)
// bounds. Callers retain the original bounds on all other variables.
template <class Q> class TransportQuotient {
    static_assert(!std::is_arithmetic_v<Q>, "Use an exact rational scalar such as mpq_class");
  public:
    using Index = std::size_t;
    using Vector = std::vector<Q>;
    using Column = std::vector<std::pair<Index, Q>>;
    using Matrix = std::vector<Column>;

  private:
    struct Edge {
        Index to, col;
    };
    using Graph = std::vector<std::vector<Edge>>;
    struct Step {
        Index parent, child, col;
    };
    struct Forest {
        std::vector<Index> post, group, roots;
        std::vector<Step> tree;
    };

    static Forest traverse(const Graph &graph, const std::vector<Index> &order) {
        Forest f;
        const Index unseen = graph.size();
        f.group.assign(graph.size(), unseen);
        std::vector<std::pair<Index, Index>> stack;
        for (auto root : order) {
            if (f.group[root] != unseen)
                continue;
            auto group = f.roots.size();
            f.roots.push_back(root);
            f.group[root] = group;
            stack.emplace_back(root, 0);
            while (!stack.empty()) {
                auto &frame = stack.back();
                auto i = frame.first;
                if (frame.second == graph[i].size()) {
                    f.post.push_back(i);
                    stack.pop_back();
                    continue;
                }
                auto edge = graph[i][frame.second++];
                if (f.group[edge.to] != unseen)
                    continue;
                f.group[edge.to] = group;
                f.tree.push_back({i, edge.to, edge.col});
                stack.emplace_back(edge.to, 0);
            }
        }
        return f;
    }

    Matrix original_;
    Vector scale_, price_, mass_;
    std::vector<Index> group_;
    std::vector<Step> inward_, outward_;
    Index groups_;

    void check_rows(const Vector &v) const {
        if (v.size() != scale_.size())
            throw std::invalid_argument("wrong original row dimension");
    }

  public:
    Matrix columns;
    Vector cost;
    std::vector<Index> kept;

    TransportQuotient(Index m, Matrix matrix, const Vector &objective,
                      const std::vector<bool> &eligible = {})
        : original_(std::move(matrix)), scale_(m), price_(m), mass_(original_.size()) {
        if (original_.size() != objective.size())
            throw std::invalid_argument("wrong objective dimension");
        if (!eligible.empty() && eligible.size() != original_.size())
            throw std::invalid_argument("wrong eligibility dimension");
        Graph adjacent(m), out(m), in(m);
        std::vector<Index> order(m);
        for (Index i = 0; i < m; ++i)
            order[i] = i;
        for (Index j = 0; j < original_.size(); ++j) {
            const auto &col = original_[j];
            for (Index k = 0; k < col.size(); ++k)
                if (col[k].first >= m || (k && col[k - 1].first >= col[k].first) ||
                    col[k].second == 0)
                    throw std::invalid_argument("expected sorted, nonzero sparse column entries");
            if (col.size() != 2 || (!eligible.empty() && !eligible[j]))
                continue;
            adjacent[col[0].first].push_back({col[1].first, j});
            adjacent[col[1].first].push_back({col[0].first, j});
        }
        // On each forest edge enforce s*A=0 and p*A=c. Check every chord
        // separately. An inconsistent chord remains an ordinary column.
        auto forest = traverse(adjacent, order);
        for (auto root : forest.roots)
            scale_[root] = 1;
        for (auto edge : forest.tree) {
            const auto &col = original_[edge.col];
            Index k = col[0].first == edge.parent ? 0 : 1;
            const Q &a = col[k].second, &b = col[1 - k].second;
            scale_[edge.child] = -a * scale_[edge.parent] / b;
            price_[edge.child] = (objective[edge.col] - a * price_[edge.parent]) / b;
        }
        for (Index j = 0; j < original_.size(); ++j) {
            const auto &col = original_[j];
            if (col.size() != 2 || (!eligible.empty() && !eligible[j]))
                continue;
            const auto &[i, a] = col[0];
            const auto &[k, b] = col[1];
            if (scale_[i] * a != -scale_[k] * b || price_[i] * a + price_[k] * b != objective[j])
                continue;
            Q signed_mass = scale_[i] * a;
            bool from_first = signed_mass < 0;
            Index tail = from_first ? i : k, head = from_first ? k : i;
            mass_[j] = from_first ? -signed_mass : signed_mass;
            out[tail].push_back({head, j});
            in[head].push_back({tail, j});
        }
        auto post = traverse(out, order).post;
        std::reverse(post.begin(), post.end());
        auto components = traverse(in, post);
        group_ = std::move(components.group);
        groups_ = components.roots.size();
        if (groups_ == m) {
            group_ = order;
            std::fill(scale_.begin(), scale_.end(), 1);
            std::fill(price_.begin(), price_.end(), 0);
            columns = original_;
            cost = objective;
            for (Index j = 0; j < original_.size(); ++j)
                kept.push_back(j);
            return;
        }
        std::vector<Index> counts(groups_, 0);
        for (auto group : group_)
            ++counts[group];
        for (Index i = 0; i < m; ++i) {
            if (counts[group_[i]] == 1) {
                scale_[i] = 1;
                price_[i] = 0;
            }
            auto crosses = [&](Edge edge) { return group_[edge.to] != group_[i]; };
            out[i].erase(std::remove_if(out[i].begin(), out[i].end(), crosses), out[i].end());
            in[i].erase(std::remove_if(in[i].begin(), in[i].end(), crosses), in[i].end());
        }
        inward_ = traverse(in, components.roots).tree;
        outward_ = traverse(out, components.roots).tree;
        for (Index j = 0; j < original_.size(); ++j) {
            const auto &col = original_[j];
            if (mass_[j] != 0 && group_[col[0].first] == group_[col[1].first])
                continue;
            kept.push_back(j);
            Q c = objective[j];
            std::map<Index, Q> aggregated;
            for (const auto &[i, a] : col) {
                aggregated[group_[i]] += scale_[i] * a;
                c -= price_[i] * a;
            }
            cost.push_back(c);
            columns.emplace_back();
            for (const auto &entry : aggregated)
                if (entry.second != 0)
                    columns.back().push_back(entry);
        }
    }

    Index rows() const { return groups_; }

    Vector rhs(const Vector &b) const {
        check_rows(b);
        Vector v(groups_);
        for (Index i = 0; i < b.size(); ++i)
            v[group_[i]] += scale_[i] * b[i];
        return v;
    }

    Q objective_offset(const Vector &b) const {
        check_rows(b);
        Q v = 0;
        for (Index i = 0; i < b.size(); ++i)
            v += price_[i] * b[i];
        return v;
    }

    Vector primal(Vector b, const Vector &reduced) const {
        check_rows(b);
        if (reduced.size() != kept.size())
            throw std::invalid_argument("wrong reduced primal dimension");
        Vector x(original_.size());
        for (Index k = 0; k < kept.size(); ++k) {
            auto j = kept[k];
            x[j] = reduced[k];
            if (x[j] == 0)
                continue;
            for (const auto &[i, a] : original_[j])
                b[i] -= a * x[j];
        }
        for (Index i = 0; i < b.size(); ++i)
            b[i] *= scale_[i];
        for (bool outgoing : {true, false}) {
            const auto &tree = outgoing ? outward_ : inward_;
            Vector need = b;
            for (Q &v : need) {
                if (!outgoing)
                    v = -v;
                if (v < 0)
                    v = 0;
            }
            for (auto it = tree.rbegin(); it != tree.rend(); ++it) {
                const auto &[parent, child, j] = *it;
                x[j] += need[child] / mass_[j];
                need[parent] += need[child];
            }
        }
        return x;
    }

    // For A^T*y <= c use objective=true. For A^T*y >= 0,
    // b^T*y < 0 use objective=false. Lift recession directions via primal(0,d).
    Vector dual(const Vector &v, bool objective = true) const {
        if (v.size() != groups_)
            throw std::invalid_argument("wrong reduced dual dimension");
        Vector y(scale_.size());
        for (Index i = 0; i < y.size(); ++i) {
            y[i] = scale_[i] * v[group_[i]];
            if (objective)
                y[i] += price_[i];
        }
        return y;
    }
};
} // namespace visibility
