# Low-precision visibility pricing for strongly polynomial linear programming

[![CI](https://github.com/ElementQi/lp-visibility-batching/actions/workflows/ci.yml/badge.svg)](https://github.com/ElementQi/lp-visibility-batching/actions/workflows/ci.yml)

**[Mengqi Li](https://elementqi.github.io/) · 1 December 2026**

This repository develops complementary graph charts, sharp representation precision bounds, balanced elimination schedules, and certified screening kernels for the visibility queries in OpenAI’s [*Strongly polynomial linear programming*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026/build/lp.tex).

## The precision hierarchy (Lean-verified)

For a general LP price query on $N$ coordinates of rank $r$ ($L = 1 + \lceil\log_2 \max(1,r)\rceil$), distinguishing all one-third-visible heads exhibits a sharp three-tier precision hierarchy across input representations—even when every represented entry sign (including zeros) and all pivot indices are supplied:

| Representation / acquisition schedule | Working precision $E$ | Matching lower bound | Minor lookups per price | Lean 4.34.1 theorems |
|---|---:|---:|---:|---|
| Ordered paired triangular array (tightened) | $O(N)$ | $\Omega(N)$ | $O(N^2)$ | [`triangular_precision_lower_bound`](PrecisionSeparation.lean) |
| Balanced elimination, leaf queries only | $O(L \log N)$ | $\Omega(\log^2 N)$ at $r=\Theta(N)$ | $O(rN)$ | [`leaf_only_tree_sound`](GraphCalibration.lean) · [`leafLookups_eq`](GraphCalibration.lean) · [`staircase_leaf_lower_bound`](PrecisionSeparation.lean) |
| Balanced elimination, refreshed internal nodes | $O(\log N)$ | $\Omega(\log N)$ | $O(rNL)$ | [`refreshed_merge_closes`](GraphCalibration.lean) · [`refreshLookups_le`](GraphCalibration.lean) · [`graph_box_decoder`](BatchedVisibility.lean) · [`graph_precision_lower_bound`](PrecisionSeparation.lean) |

The complementary graph chart works directly with the upstream online minor compressor. Signed price comparisons form octagonal difference constraints on $2N$ vertices, reducing the common-lift type exponent from the published $\Theta(N^3)$ to $K = E + O(\log(N+1)+\log(E+1)) = O(\log N)$. Holding the published learner and its other budgets fixed, this saves a factor $\Theta(N^3/\log N)$ in scheduled price queries per completed run (and improves the full-run minor-request upper budget by $\Theta(N/\log^2 N)$ even against a tightened linear-precision triangular baseline). Independently, a fixed-matrix Cramer/Hadamard bound on parametric affine extensions (formalized in [`ExtensionHeight.lean`](ExtensionHeight.lean)) reduces the uniform demand range from $\log F = \Theta(D^4 J)$ to $O(D^3 J)$, saving another factor $\Theta(D)$ regardless of the calibration method. [Calibration & separating families](docs/calibration.md) · [Balanced construction](docs/balanced-calibration.md) · [Leaf staircase bound](docs/leaf-precision.md) · [Affine extension height](docs/extension-height.md)

---

## Part I · Core visibility calibration and pricing

### Build and navigate a graph chart

For an explicit rational row space, build a source once. The chart represents its priced row space in pivot/free order as $[I\mid M]$ and its polar as $[-M^\top\mid I]$. The same source supplies restricted problems, either side of the alternative, exact rational diagonal realizations, and zero-lookup coordinate price lines.

```python
from visibility.physical import PhysicalSource
from visibility.axis import AxisTable

source = PhysicalSource([[1, 0, -1, 2], [0, 1, 1, 1]])
chart = source.balanced([0, 0, 0, 0])
physical = source.realize(chart)
child = source.chart([0, 0, 0], pinned=[2], polar=True)
axes = AxisTable([0, 0, 0, 0], source.rank, source.view())
far = axes.line(2).chart(10**100)
```

- **Compressed minor interface:** [`visibility/calibration.py`](visibility/calibration.py) and [`visibility/balanced.py`](visibility/balanced.py) accept an external epoch’s exact signs and rational log proxies; [`visibility/minor_view.py`](visibility/minor_view.py) shares one parent compressor across all restrictions in target recovery.
- **Rational realization:** [`visibility/lift.py`](visibility/lift.py) computes an exact positive rational diagonal via synchronous multiplicative Bellman–Ford in $O(Nr(N-r))$ operations, transporting positive-margin chart solutions back to the original LP. [Proof](docs/rational-lift.md)
- **Price lines:** [`visibility/axis.py`](visibility/axis.py) answers arbitrarily distant single-coordinate price changes from one stable minor table with zero additional minor requests and at most one pivot exchange. [Axis theorem](docs/price-lines.md)
- **Exact rational shared-row reflection:** [`visibility/reflection.py`](visibility/reflection.py) computes exact rational two-sided visibility certificates via nonexpansive integer reflections on a calibrated paired basis.
- **Learner constants:** [`docs/price-tree.md`](docs/price-tree.md) records rational certificates for four-slot ($O(N^{48}\log(NR+1))$) and five-slot ($O(N^{39}\log(NR+1))$) schedules; see [Concurrent work](#related-work-and-concurrent-projects) for tighter arity-4/6 bounds proved in Lean by `klamike/stronglypolynomial`.

### Remove arbitrary positive coordinate scales

A spanning forest of the original basis graph gives an exact canonical form under positive diagonal coordinate scaling. The compressor’s uniform dissociation cap then drops to $D = O((q+1)\log(q+2))$ in terms of the cycle rank $q$ (number of off-tree chords). With $q \le 2$, four-bit entries ($\le 8$) suffice to preserve all 201 rational sign profiles of the 40 maximal-minor forms; one short LP and one original cofactor recover an exact target circuit. [Proof and finite table](docs/projective.md)

```python
from visibility.projective import forest_form, small_chord_rows, lift_elementary_target

matrix = [[1, 0, 2, 4, 3], [0, 1, 1, 7, 11]]
form = forest_form(PhysicalSource(matrix))
rows = small_chord_rows(form)
original = lift_elementary_target(matrix, rows, rows[0], target=0)
assert original == tuple(matrix[0])
```

### One batch LP and C++17 interval screening

Write $u_j = y_{j+}+\epsilon$ for the nonnegative shifted positive block (or $x_j = (a,aM)_j + Nd$ for a complementary graph with entry error $d$). Put $\tau = 1/(32N)$ and maximize $\sum_j t_j$ subject to the box constraints and $0 \le t_j \le \min(x_j, \tau)$. For any feasible point with additive gap $g \le \tau/32$:

$$(\tau - t_i)(1/4 - N\tau) \le g,$$

so every positive-visible head reaches $t_i \ge 6\tau/7 > \tau/2$, while orthogonality forces every polar-visible head strictly below $\tau/2$. Both implications hold for the same LP answer regardless of degeneracy.

Before assembling the batch LP, two C++17 headers certify signs directly in integer interval arithmetic:
- **Paired-basis screen** ([`include/visibility/screen.hpp`](include/visibility/screen.hpp)): applies outward-rounded dyadic intervals and quantized echelon proposals.
- **Graph screen with sparse dictionary pass** ([`include/visibility/graph.hpp`](include/visibility/graph.hpp)): tightens both sides directly from the fundamental graph equations $[I\mid M]$ and $[-M^\top\mid I]$ with lumped truncation/error charges before falling back to projected proposals and a residual batch LP.

```cpp
#include "visibility/screen.hpp"

auto labels = visibility::screen(paired_basis, entry_error);
```

**Fixed-price benchmarks** (timings start after graph construction; single-threaded HiGHS 1.12.0 on Intel Xeon Gold 6240C):
- Against the compact graph batch in HiGHS, the graph screen won **15/20** held-out public LP–price pairs (median ratio **2.24×**, worst regression RGN at 9.66 ms vs 40.19 ms), **24/24** Heart SVM budget pairs (**3.91×**), and **23/24** pairs across cancer/digits/iris/wine (**2.35×**).
- Adding the sparse dictionary pass achieved a median **1.12×** speedup over the prior release screen on the 20 public LP–price pairs (all 16 changed labels had independently certified primal/polar visibility below 0.032). [Full measurements, regressions, and reproduction](docs/graph-benchmark.md) · [Paired lp_solve benchmark](bench/reference.csv) · [Screened vs full batch](bench/screen_reference.csv)

---

## Check the Lean 4 proofs and test suite

The repository pins **Lean 4.34.1** and Mathlib `d13f23b7` (matching upstream `openai/math`). Every Lean module prints the axioms of its main theorems; all depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`s.

| Lean module | Formally verified theorems |
|---|---|
| [`BatchedVisibility.lean`](BatchedVisibility.lean) | `cap_deficit`, `exact_saturation`, `price_labels`, `paper_box_decoder`, `graph_box_decoder` ($O(\log N)$ precision), `interval_row_bound`, `dictionary_row_bound`, `residual_fraction` |
| [`GraphCalibration.lean`](GraphCalibration.lean) | `signed_price_iff`, `cycle_type_transfer`, `exchange_gain`, `schur_error`, `near_identity_solve`, `rechart_factor_bound`, `rechart_injective`, `rechart_error_bound`, `merge_amplification_le`, `refresh_quotient_error`, `refreshed_merge_closes`, `ElimTree.leafLookups_eq`, `ElimTree.refreshLookups_le`, `ElimTree.leaf_only_tree_sound` |
| [`PrecisionSeparation.lean`](PrecisionSeparation.lean) | `graph_precision_lower_bound` ($\Omega(\log N)$), `triangular_precision_lower_bound` ($\Omega(N)$), `staircase_leaf_lower_bound` ($\Omega(\log^2 N)$) |
| [`ExtensionHeight.lean`](ExtensionHeight.lean) | `det_abs_le_prod_row_l1`, `det_abs_le_pow_row_l1`, `cramer_abs_le`, `rational_system_linear_height`, `affine_extension_height` ($F_{\rm new}=(D+2)^2(A+1)^D U\eta^{-1}$), `extension_range_cubic_exponent` ($O(D^3 J)$) |
| [`BoundCertificates.lean`](BoundCertificates.lean) | `weak_duality`, `optimal_replay`, `farkas_replay` |

```sh
# Python tests (17 unit tests + exact rational price-tree & 2-chord checkers)
make test-python

# C++17 tests with -Wall -Wextra -Wpedantic (requires GMP for transport/farkas/optimal)
make test-cpp

# Lean 4.34.1 build (requires Elan)
lake exe cache get
lake build
```

You can also install the pure-Python `visibility` package locally with `pip install -e .`.

---

## Part II · Standalone exact LP utilities (outside the pricing paper)

Alongside the visibility-pricing work, the repository includes three self-contained, GMP-backed C++17 headers for ordinary rational LPs. These are independent engineering utilities rather than claims about strongly polynomial LP complexity:

- **Cost-preserving transport block contraction** ([`include/visibility/transport.hpp`](include/visibility/transport.hpp), [docs/transport.md](docs/transport.md)): contracts zero-reduced-cost strongly connected generalized-flow components inside arbitrary equality-form LPs and lifts primal, dual, recession, and Farkas records. Gave a 7.48× end-to-end speedup on a generated 5,760-row linked-transport family, while running slower than direct HiGHS on all 5 eligible public MPS relaxations (hence opt-in).
- **Exact Farkas certificate recovery from numerical rays** ([`include/visibility/farkas.hpp`](include/visibility/farkas.hpp), [docs/farkas.md](docs/farkas.md)): projects floating-point rays onto exact rational support faces and replays them against original row/column bounds. Recovered independently verified rational certificates on all 29 Netlib LP/INFEAS models (3.155 s vs 5.455 s summed median wall time against forced-rational SoPlex 7.1.0 without PaPILO).
- **Exact optimality certificate recovery from candidate bases** ([`include/visibility/optimal.hpp`](include/visibility/optimal.hpp), [docs/optimal.md](docs/optimal.md)): standard rational LP basis verification using one sparse LU elimination for both $Bx = h$ and $B^\top y = c$, paired with [`BoundCertificates.lean`](BoundCertificates.lean).

---

## Related work and concurrent projects

- **Upstream algorithm:** OpenAI’s [*Strongly polynomial linear programming*](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026) supplies the online minor compressor, calibrated visibility pricing, and global recursive market framework.
- **Concurrent GitHub efforts (Nov 2026):**
  - [`klamike/stronglypolynomial`](https://github.com/klamike/stronglypolynomial) formalizes the recursive market search and abstract query complexity in Lean 4.34.1, establishing tighter learner probe exponents ($O(N^{46})$ at arity 4 and $O(N^{35})$ at arity 6, superseding our arity-4 $N^{48}$ note in [docs/price-tree.md](docs/price-tree.md)), a Lean-verified dissociation bound $D < 12 d^2 \lceil\log_2(d+1)\rceil$, upstream Lean patches, and an independent signed-difference lift + linear-precision ($K \le 20N$) triangular calibration proof. Our complementary graph charts ($O(\log N)$ precision), matching $\Omega(N)$ / $\Omega(\log^2 N)$ / $\Omega(\log N)$ separation proofs, balanced elimination schedules, $O(D^3 J)$ affine extension height, and C++ screening kernels are orthogonal and complementary.
  - [`blegat/CircuitPrices.jl`](https://github.com/blegat/CircuitPrices.jl) provides a Julia exact-arithmetic reference implementation of Sections 3–6 of the upstream preprint.
  - [`lluiseriksson/openai-strongly-polynomial-lp-certificates`](https://github.com/lluiseriksson/openai-strongly-polynomial-lp-certificates) provides a constructive Lean 4 kernel and zero-float auditor for the upstream LP trichotomy, QP, and contraction mechanisms.
- **Classical precedents:** Determinant exchanges and bounded interpolation coefficients follow barycentric spanners and strong rank-revealing QR ([Awerbuch and Kleinberg](https://www.cs.cornell.edu/~rdk/papers/OLSP.pdf), [Gu and Eisenstat](https://doi.org/10.1137/0917055)); signed difference-bound doubling follows octagonal abstract domains ([Miné](https://doi.org/10.1007/s10990-006-8609-1)); single-program maximum-support and complementary-subspace methods include [Mehdiloozad et al.](https://arxiv.org/abs/1503.09014), [Peña and Soheili](https://arxiv.org/abs/2003.08911), and [Ben-Ameur and Maddaloni](https://arxiv.org/abs/2609.37589); forest gauge normalization follows [Pendavingh and van Zwam](https://arxiv.org/abs/0806.4487); exact rational basis verification follows [Gleixner, Steffy, and Wolter](https://optimization-online.org/wp-content/uploads/2015/06/4948.pdf).

The research, implementation, and Lean proofs were developed with AI assistance. Code and text are available under the [Apache License 2.0](LICENSE).
