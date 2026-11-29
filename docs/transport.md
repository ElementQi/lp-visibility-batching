# Contract cost-preserving transport blocks in an LP

Consider a rational equality-form LP minimizing ${c}^{\mathsf T}x$ subject to $Ax=b$. A group of nonnegative, uncapacitated variables can transport mass among equations and pay exactly the change in a row potential. Such a group needs only one aggregate equation. Other columns can be dense, couple different groups and have arbitrary costs. The implementation discovers eligible groups once for a given matrix and objective. The quotient can be reused for different right-hand sides. [C++17 implementation](../include/visibility/transport.hpp)

## Interface

Use an exact rational field such as GMP's `mpq_class`. A sparse column consists of nonzero `(row, coefficient)` pairs sorted by row. By default variables have bounds `[0,+infinity)`. For a mixed-bound LP pass an eligibility mask, setting a bit only for variables with those bounds. Transfer the bounds on every retained variable through `kept`. Convert ranged rows to equalities with bounded row-activity variables where necessary.

```cpp
using Q = visibility::TransportQuotient<mpq_class>;
Q quotient(row_count, columns, costs, eligible);
auto reduced_rhs = quotient.rhs(b);
// Solve using quotient.columns, quotient.cost and reduced_rhs.
auto x = quotient.primal(b, reduced_x);
auto y = quotient.dual(reduced_y);
auto optimum = quotient.objective_offset(b) + reduced_optimum;
```

For the nonnegative standard form, `dual(v, false)` lifts a reduced Farkas price with ${A'}^\mathsf T v\ge0$ and ${b'}^\mathsf T v<0$. To lift an unbounded solution, lift its feasible point with `primal(b, point)` and its improving direction with `primal(zero_rhs, direction)`. In a bounded-variable model the original bounds and their dual contributions on retained variables accompany these records.

## Acquisition and exact equivalence

Take two-entry eligible columns as edges of an undirected graph. On a spanning forest set root scale $s=1$ and potential $p=0$. For each tree column with entries $a_u,a_v$, solve

$$
s_u a_u+s_v a_v=0,\qquad p_u a_u+p_v a_v=c_j.
$$

Every scale is nonzero. Test both identities exactly for each chord. Orient every accepted edge from its negative scaled entry to its positive scaled entry. Every internal edge of a strongly connected component can transport an arbitrary nonnegative amount at zero reduced cost. A failed chord or crossing edge remains an ordinary variable. The choice of forest can affect detection. This construction uses two familiar operations, gain rescaling and contraction of zero-reduced-cost components. Here they act inside an LP with unrestricted surrounding columns and preserve the original objective and certificates. [Végh on generalized flows](https://eprints.lse.ac.uk/69679/1/Vegh_Strongly%20polynomial.pdf) · [Unit-capacity minimum-cost flow, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.406/LIPIcs.STACS.2015.406.pdf)

Let $J$ be the retained columns and let row $K$ of $T$ have entry $s_i$ at each row $i$ in component $K$. Singletons may use $s_i=1,p_i=0$. The reduced LP has

$$
A'=TA_J,\quad b'=Tb,\quad c'=c_J-A_J^\mathsf T p,\quad
v(b)=p^\mathsf T b+v'(Tb).
$$

Projection retains the coordinates in $J$. Conversely, for a reduced feasible vector subtract its original column activities from $b$ and multiply each residual by its row scale. The signed residuals in a component sum to zero. Route every supply to a root using an inward directed tree, and send every demand from the root on an outward tree. One reverse traversal per tree accumulates subtree amounts. Divide each routed amount by the positive scaled edge magnitude and add it to that variable. This restores all original equations, preserves the retained variables and inserts nonnegative flow. The two forest identities give the displayed objective formula for every lifted point. Using $b=0$ proves the same identity for recession costs.

A reduced dual price lifts by $y=p+T^\mathsf T v$. Removed columns have zero reduced cost and retained columns preserve each reduced slack. Conversely, for any original feasible dual price, $(y_i-p_i)/s_i$ is nonincreasing along all internal arcs by the dual inequalities. Strong connectivity makes it constant on the component. Setting the objective to zero in this argument gives the Farkas lift using $T^\mathsf T v$ for the already selected quotient.

Forest acquisition and routing use a linear number of operations in the incidence size. With ordered maps, formation of the reduced matrix takes $O((m+n+\mathrm{nnz}(A))\log(m+2))$ arithmetic and indexing operations. Along a forest path, each scale is a product of input ratios. A price is a sum of at most $m$ products along that path. Clearing their input denominators gives polynomial encoding length, as do aggregation and lifting relative to the supplied rational records. A residual LP still has to be solved.

## Original-objective measurements

The generated family contains six linked transport blocks with nonuniform dyadic gains, nonzero arc costs and three-entry coupling columns. Both paths use single-threaded HiGHS 1.12.0 with its default presolve. The direct arm below starts with binary64 sparse columns already assembled. The contraction arm starts with rational columns and pays for recognition, sparse assembly, solution and reconstruction. The independent check after each timer requires exact primal feasibility, dual feasibility and equality of the two objectives on the original LP. Each entry is the median of seven runs after warm-up, with three arms in rotating order. The third arm assembles the direct LP inside its timer. [Benchmark](../bench/transport.cpp) · [All measured runs](../bench/transport_reference.csv)

| Original rows × columns | Prepared direct HiGHS | Contract and solve | Speed ratio |
|---|---:|---:|---:|
| 72 × 234 | 1.59 ms | 1.15 ms | 1.39× |
| 360 × 1,098 | 8.11 ms | 2.65 ms | 3.07× |
| 1,440 × 4,338 | 56.82 ms | 10.26 ms | 5.54× |
| 5,760 × 17,298 | 323.38 ms | 43.24 ms | 7.48× |

Each reduced instance has six rows and eighteen columns. Choosing a family with growing components makes the amount of eliminable structure grow with size.

In a separate scan of the pinned HiGHS test collection, 56 MPS files supplied finite linear objectives and coefficient arrays for the scan. Five had an eligible contraction. We ran all five on their continuous relaxations, starting both clocks after native MPS parsing. The exact preprocessing arm includes conversion of native binary64 data to rationals, encoding row activities, solution and postsolve. The direct arm uses the native bounds and ranged rows. Both arms gave the same status on all five. Four were optimal, with matching objective values and checked original-coordinate numerical KKT residuals. Both reported unboundedness on gas11. Times below are seven-run medians. [MPS driver](../bench/transport_mps.cpp) · [Pinned models](https://github.com/ERGO-Code/HiGHS/tree/755a8e027a99a8d4ecf153a8dde4b2a767cdf384/check/instances)

| Model | Equations removed | Direct | Contract and solve |
|---|---:|---:|---:|
| gas11 | 41 | 10.63 ms | 14.83 ms |
| greenbea | 7 | 327.48 ms | 400.45 ms |
| issue-2290 | 1 | 0.50 ms | 0.95 ms |
| issue-2446 | 132 | 11.88 ms | 29.72 ms |
| stair | 1 | 19.08 ms | 32.28 ms |

The public examples show why the reduction is opt-in. For instance, rewriting the row bounds in issue-2446 increased the solver input from 2,200 to 2,914 columns despite eliminating 132 equations.

With GMP headers and libraries installed, build the controls from the repository root. HIGHS names the source tree and HB its shared-library build.

```sh
g++ -O3 -std=c++17 bench/transport_test.cpp -lgmpxx -lgmp -o /tmp/test-transport
/tmp/test-transport
for name in transport transport_mps; do
  g++ -O3 -std=c++17 -I"$HIGHS/highs" -I"$HB" "bench/$name.cpp" \
    -L"$HB/lib" -Wl,-rpath,"$HB/lib" -lhighs -lgmpxx -lgmp -o "/tmp/$name"
done
/tmp/transport
/tmp/transport_mps "$HIGHS/check/instances/gas11.mps" "$HIGHS/check/instances/greenbea.mps" \
  "$HIGHS/check/instances/issue-2290.mps" "$HIGHS/check/instances/issue-2446.mps" \
  "$HIGHS/check/instances/stair.mps"
```
