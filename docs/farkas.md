# Exact infeasibility certificates from a proposed support

For row intervals on $Ax$ and coordinate intervals on $x$, a row multiplier $y$ fixes the coordinate multiplier $z=-A^Ty$. For each nonzero multiplier $p_i$ in $(y,z)$, take its lower endpoint $e_i$ if $p_i>0$ and its upper endpoint if $p_i<0$. Finite selected endpoints and a positive margin $\sum_i p_i e_i$ prove infeasibility. Every feasible point would give $0=y^TAx+z^Tx\ge\sum_i p_i e_i$. The C++17 header uses GMP rationals. It returns the sparse pair of multipliers and the exact margin. [Header](../include/visibility/farkas.hpp)

The Lean theorem `farkas_replay` proves soundness of the endpoint checks on the original rational model. [Formal proof](../BoundCertificates.lean)

## Reconstruction with exact support information

Suppose a subset $S$ of rows may have nonzero prices, and $Z$ specifies coordinate prices that must vanish. Restrict $y$ to $S$ and form $E=A_{S,Z}^T$. When $\dim\ker E=1$ and one orientation on that line certifies infeasibility, **the sets alone suffice**. Set all anchors on $S$ to one. Echelon elimination leaves one nonpivot coordinate, which retains its value one. Back substitution therefore returns a nonzero generator. Trying both orientations and checking all physical intervals recovers a certificate. This works with arbitrary rational coefficients, free variables, equalities and redundant rows.

Every infeasible finite system with consistent individual intervals admits such a pair of sets. Farkas' lemma gives a price with positive margin. Intersect the graph of $y\mapsto -A^Ty$ with the closed sign orthant of this certificate, fixing zero components to zero. The cone is pointed because the row price coordinates lie in one orthant. The margin is linear there, with zero prices contributing zero. At least one extreme ray has positive margin. Take $S$ to be its nonzero row coordinates and $Z$ its zero column prices. If $\ker E$ on $S$ had dimension greater than one, small perturbations in both directions along an independent kernel vector would preserve every strict sign and every zero. This contradicts extremality. Thus the single free coordinate argument applies. Individually reversed bounds can be reported directly on input.

Given $S,Z$, dense elimination takes $O(|S||Z|\min(|S|,|Z|))$ arithmetic operations plus input scanning and verification. Rational echelon coefficients are ratios of minors and have polynomial encoding length in the input. Finding the appropriate sets is the remaining search problem. This statement makes no assumption about the pivot count of a floating solver.

```cpp
#include "visibility/farkas.hpp"
namespace fk = visibility::farkas;
// 3x >= 1, 7x <= 0, x free
fk::Model lp{{{{0, 3}}, {{0, 7}}}, {{1, {}}, {{}, 0}}, {{{}, {}}}};
auto from_sets = fk::repair_face(lp, {{0, 1}, {1, 1}}, {0});
auto from_prices = fk::repair(lp, {1.0, -3.0 / 7});
```

## Acquiring the sets from a numerical proposal

Direct replay often fails on a free column where a tiny rounding error violates exact stationarity. The repair tries equations on free columns and one-sided columns with near cancellation, then projects the proposed prices onto those equations. On failure it tries a pivot ordering that preserves large prices as anchors and forces wrong-sign prices to zero. Each success is checked against all original bounds. The threshold affects which faces get tried. An empty result leaves the LP status unresolved.

On all 29 continuous models in Netlib LP/INFEAS read in exact decimal arithmetic, direct dyadic replay accepted 13, coordinatewise continued fractions in three gauges accepted 20, an initial face pass accepted 22, and adaptive repair accepted 29. A separate exact inverse-basis row implementation also accepted 29. The latter uses the returned simplex basis. Face repair only needs the proposed row multipliers. The 29 models all have the same outcome and several come from related families. On a separate mixed set of 35 small HiGHS test files, adding the initial face pass to a numerical basis and raw-ray portfolio reduced the sum of per-model median times from 81.77 to 60.12 ms. Two COIN streams had zero additional certificates. [Netlib models](https://netlib.org/lp/infeas/) · [Safe bounding and rational reconstruction](https://optimization-online.org/wp-content/uploads/2025/02/Analyzing_the_numerical_correctness_of_B_B_decisions_for_MIP-1.pdf) · [Black-box certificate construction](https://drops.dagstuhl.de/storage/00lipics/lipics-vol379-cp2026/html/LIPIcs.CP.2026.52/LIPIcs.CP.2026.52.html)

On the same 29 decimal files, we alternated fresh processes three times per model. The comparator was SoPlex 7.1.0 with rational input, forced rational solve, zero feasibility and optimality tolerances, and rational ray export. The candidate read the MPS, ran HiGHS and exported its repaired rational prices. Sums of per-model median wall time were **5.455 s for SoPlex and 3.155 s for the candidate**, a ratio of **1.73**. The candidate was faster on 24 models and slower on five. The median individual ratio was 1.56. This single-machine run used an optimized SoPlex build without PaPILO. Independent certificate checking is outside both timers. [174 observations](../bench/farkas_reference.csv) · [Per-file coverage and input hashes](../bench/farkas_coverage.csv)

## Reproduce on the original MPS data

The kernel depends only on GMP. The example uses SoPlex 7.1.0 to read MPS coefficients as exact rationals and HiGHS 1.12.0 for its numerical ray. MPS files in the Netlib directory can be unpacked with the Netlib emps utility. The Python checker reads those fixed-field decimal files independently, selects the first RHS and bounds vectors, and verifies each multiplier with Fraction arithmetic. [Netlib decoder](https://netlib.org/lp/data/emps.c)

```sh
c++ -O2 -std=c++17 -Iinclude bench/farkas_test.cpp -lgmpxx -lgmp -o /tmp/farkas-test
/tmp/farkas-test
c++ -O2 -std=c++17 -I"$HIGHS_SRC/highs" -I"$HIGHS_BUILD" \
    -I"$SOPLEX_SRC/src" -I"$SOPLEX_BUILD" bench/farkas_mps.cpp \
    "$SOPLEX_BUILD/lib/libsoplex.a" -L"$HIGHS_BUILD/lib" -Wl,-rpath,"$HIGHS_BUILD/lib" \
    -lhighs -lgmpxx -lgmp -lz -lpthread -o /tmp/farkas-mps
/tmp/farkas-mps "$MODELS"/*.mps > /tmp/prices.txt
python3 bench/verify_farkas.py /tmp/prices.txt "$MODELS"
python3 bench/farkas_compare.py "$SOPLEX_BUILD/bin/soplex" /tmp/farkas-mps "$MODELS"
```
