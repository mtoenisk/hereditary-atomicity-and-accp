# Riemann–Roch arithmetic subset

This directory contains the twelve-module import closure needed for the sole-pole
construction in `CharP/FunctionFieldSolePole.lean`. The source is Guanghao Li's
[Riemann–Roch for function fields](https://github.com/vaca22/riemann-roch-function-fields),
at immutable revision
[`dbca5beed1da77e2ecd1eec207d0451fa57e8aa6`](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6).
It is redistributed under Apache-2.0; see [LICENSE](LICENSE). Upstream copyright
and author notices are retained. Upstream contains no separate NOTICE file.

The original toolchain was Lean 4.31.0 with mathlib
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. This copy uses the existing project
pins, Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
No dependency versions were changed. Internal imports have the prefix
`HereditaryAtomicity.ThirdParty.RiemannRoch`; upstream declaration namespaces
are retained so the mathematical interfaces and provenance remain recognizable.

Compatibility changes update inertia and ramification degrees to the current
APIs, use the current finite-module ramification identity, repair simplifier
and finitely-supported-function API changes, and remove obsolete tactics and
proof-instance style warnings. Every copied file has a modification notice.

The one substantive generalization is `Chart.defect_le_chart_family` in
`Genus/Basic.lean`: its full-constant-field hypothesis is removed. The proof
uses the already proved upper bound on the degree of the chart pole divisor,
which suffices for bounded defects, and nonnegativity of Riemann–Roch dimension.
It does not need the stronger degree equality or the assertion that the space
of everywhere-regular functions has dimension one. Consequently the sole-pole
construction compares the actual dimensions of `L(nP)` and `L(0)` and works
over the original constants. It uses an independently supplied finite separable
rational-function-field chart.

This subset includes divisor/product-formula, valuation-place, finite-dimensional
Riemann–Roch-space, and bounded-defect infrastructure. It excludes the full
Riemann–Roch duality/canonical-divisor and elliptic-curve developments. It does
not claim a standalone finite Picard-group theorem. The project instead uses a
sole-pole separating coordinate followed by finite affine class-group torsion
and the product formula to obtain the prescribed principal divisor.

All copied modules and the sole-pole construction are checked by the package's
normal import-coverage, build, and transitive axiom audit.
