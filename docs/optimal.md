# Exact optimality from a candidate LP basis

For a minimization LP with objective cᵀx, row bounds on Ax and variable bounds on x, pass the original rational data and the row and column statuses of a candidate simplex basis. The C++17 header uses GMP rationals and shares the interval model used by the Farkas verifier. Both functions return an optional certificate containing the primal point, row prices, reduced costs and objective. An empty result leaves the LP status unresolved. Dimension errors throw an exception. Use canonical GMP rationals as inputs. [Header](../include/visibility/optimal.hpp)

The Lean theorem `optimal_replay` proves soundness of the endpoint checks on the original rational model. [Formal proof](../BoundCertificates.lean)

~~~cpp
#include "visibility/optimal.hpp"
namespace op = visibility::optimal;
using S = op::Status;

// Minimize x - 2z with 1 <= 3x + z <= 7, x free, 0 <= z <= 2.
op::Model model{{{{0, 3}, {1, 1}}}, {{1, 7}}, {{{}, {}}, {0, 2}}};
auto result = op::recover(model, {1, -2}, {S::lower}, {S::basic, S::upper});
// x = -1/3, z = 2, row price = 1/3, objective = -13/3.
~~~

A basic row denotes a basic row activity with zero row price. A basic column denotes an unknown primal coordinate. For either kind of nonbasic entry, use lower or upper for a finite endpoint, or zero for an assignment at zero. An equality or fixed variable can use either endpoint. Map solver-specific statuses to these meanings. Supply the objective offset separately when reporting the objective of a model with an offset.

Let I be the nonbasic rows and J the basic columns. Fix the remaining columns at their assigned values and subtract their contribution from the selected row endpoints to form h. Then solve Bx_J=h and Bᵀy_I=c_J with B=A[I,J]. The same exact elimination supplies both solutions. Unequal index counts, unavailable endpoints, singular bases, and failed physical checks return an empty result.

For a point and prices obtained elsewhere, call `op::replay(model,cost,point,prices)` directly. It checks primal feasibility and forms z=c−Aᵀy. Each positive row or coordinate price must attain its lower bound, and each negative price its upper bound. For any feasible u, the objective difference is yᵀA(u−x)+zᵀ(u−x)≥0, proving optimality. This replay covers even rows and columns absent from the factorization.

Exact basis verification is an established technique in rational LP. This implementation provides a standalone certificate interface for the original bounded model alongside the repository's infeasibility checker. [Gleixner, Steffy and Wolter](https://optimization-online.org/wp-content/uploads/2015/06/4948.pdf)

~~~sh
c++ -O2 -std=c++17 -Iinclude bench/optimal_test.cpp -lgmpxx -lgmp -o /tmp/lp-optimal-test
/tmp/lp-optimal-test
~~~
