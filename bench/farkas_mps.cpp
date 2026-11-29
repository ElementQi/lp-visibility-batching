// SPDX-License-Identifier: Apache-2.0
// Read exact decimal input with SoPlex, obtain a numerical ray from HiGHS,
// emit a rational certificate for each successful model.
#include "../include/visibility/farkas.hpp"
#include "soplex.h"
#include <interfaces/highs_c_api.h>
#include <filesystem>
#include <iostream>
#include <memory>

namespace fk = visibility::farkas;

static fk::Q rational(const soplex::Rational& value) {
    fk::Q result;
    mpq_set(result.get_mpq_t(), value.backend().data());
    return result;
}

static fk::Interval bounds(const soplex::Rational& lower, const soplex::Rational& upper) {
    fk::Interval result;
    if (lower > -soplex::infinity) result.lower = rational(lower);
    if (upper < soplex::infinity) result.upper = rational(upper);
    return result;
}

static bool run(const char* path) {
    soplex::SoPlex reader;
    reader.setIntParam(soplex::SoPlex::VERBOSITY, 0);
    reader.setIntParam(soplex::SoPlex::READMODE, soplex::SoPlex::READMODE_RATIONAL);
    reader.setIntParam(soplex::SoPlex::SYNCMODE, soplex::SoPlex::SYNCMODE_AUTO);
    if (!reader.readFile(path)) throw std::runtime_error("MPS read failed");

    fk::Model model;
    int m = reader.numRowsRational(), n = reader.numColsRational();
    model.rows.resize(m);
    std::vector<double> cost(n), row_lower, row_upper, lower, upper, entries;
    std::vector<HighsInt> starts, indices;
    for (int i = 0; i < m; ++i) {
        model.row_bounds.push_back(bounds(reader.lhsRational(i), reader.rhsRational(i)));
        const auto& b = model.row_bounds.back();
        row_lower.push_back(b.lower ? b.lower->get_d() : -1e30);
        row_upper.push_back(b.upper ? b.upper->get_d() : 1e30);
        const auto& row = reader.rowVectorRational(i);
        for (int k = 0; k < row.size(); ++k) model.rows[i][row.index(k)] = rational(row.value(k));
        starts.push_back(indices.size());
        for (const auto& [j, a] : model.rows[i]) {
            indices.push_back(j);
            entries.push_back(a.get_d());
        }
    }
    starts.push_back(indices.size());
    for (int j = 0; j < n; ++j) {
        model.column_bounds.push_back(bounds(reader.lowerRational(j), reader.upperRational(j)));
        const auto& b = model.column_bounds.back();
        lower.push_back(b.lower ? b.lower->get_d() : -1e30);
        upper.push_back(b.upper ? b.upper->get_d() : 1e30);
        cost[j] = rational(reader.objRational(j)).get_d();
    }
    std::unique_ptr<void, decltype(&Highs_destroy)> solver(Highs_create(), Highs_destroy);
    auto h = solver.get();
    Highs_setBoolOptionValue(h, "output_flag", 0);
    Highs_setIntOptionValue(h, "threads", 1);
    if (Highs_passLp(h, n, m, indices.size(), kHighsMatrixFormatRowwise, kHighsObjSenseMinimize,
                     0, cost.data(), lower.data(), upper.data(), row_lower.data(), row_upper.data(),
                     starts.data(), indices.data(), entries.data()) < 0 || Highs_run(h) < 0 ||
        Highs_getModelStatus(h) != kHighsModelStatusInfeasible) return false;
    std::vector<double> ray(m);
    HighsInt available = 0;
    if (Highs_getDualRay(h, &available, ray.data()) < 0 || !available) return false;
    auto proof = fk::repair(model, ray);
    if (!proof) return false;
    std::cout << "model " << std::filesystem::path(path).filename().string() << ' ' << m << ' ' << n << '\n';
    for (const auto& [i,p] : proof->row_prices) std::cout << i << ' ' << p << '\n';
    for (const auto& [j,p] : proof->column_prices) std::cout << m+j << ' ' << p << '\n';
    return true;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    bool all = true;
    for (int i = 1; i < argc; ++i)
        if (!run(argv[i])) {
            std::cerr << argv[i] << " unresolved\n";
            all = false;
        }
    return all ? 0 : 1;
}
