"""Certify both invisibility bounds for each changed output using rational box prices."""
from fractions import Fraction as F
from collections import defaultdict
import argparse
import sys, csv
from pathlib import Path
import numpy as np
from scipy.optimize import linprog


def certify(M, head, radius):
    r, d = M.shape
    g = np.eye(1, r, head)[0] if head < r else M[:, head - r]
    sol = linprog(
        -g,
        A_ub=np.vstack((M.T, -M.T)),
        b_ub=[1] * d + [0] * d,
        bounds=(0, 1),
        method="highs",
    )
    assert sol.success
    marginal = sol.ineqlin.marginals
    a = [F(float(v)).limit_denominator(10**8) for v in marginal[d:] - marginal[:d]]
    # When the objective is itself a free graph column, combine its uncertainty
    # with the uncertainty in the very same column of the multiplier product.
    weight = [int(head == r + j) - v for j, v in enumerate(a)]
    nz = [(j, v) for j, v in enumerate(weight) if v]
    margin = radius * sum(abs(v) for _, v in nz)
    bound = sum(max(0, v) for v in a)
    for i, row in enumerate(M):
        val = int(head == i) + sum(F(float(row[j])) * v for j, v in nz)
        bound += max(0, val + margin)
    assert bound < F(1, 3), (head, bound)
    return bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "table", type=Path, help="CSV from the graph driver in reference mode"
    )
    parser.add_argument(
        "fixtures", type=Path, help="directory of the changed graph fixtures"
    )
    args = parser.parse_args()
    data = defaultdict(dict)
    with args.table.open() as stream:
        for row in csv.DictReader(stream):
            assert row["status"] == "ok"
            mask = data[row["case"]].setdefault(row["mode"], row["labels"])
            assert mask == row["labels"]
    w = csv.writer(sys.stdout)
    w.writerow(["case", "slot", "positive_upper", "polar_upper"])
    for name, masks in data.items():
        a, b = masks["0"], masks["1"]
        if a == b:
            continue
        _, r, d, *values = (args.fixtures / name).read_text().split()
        M = np.array([float.fromhex(v) for v in values]).reshape(int(r), int(d))
        for i, (x, y) in enumerate(zip(a, b)):
            if x != y:
                pos = certify(M, i, F(1, 2**50))
                polar = certify(-M.T, (i - int(r)) % len(a), F(1, 2**50))
                w.writerow([name, i, pos, polar])


if __name__ == "__main__":
    main()
