# Third-party notices

## Sources included in the package

Twelve modules under `HereditaryAtomicity/ThirdParty/RiemannRoch/` come from Guanghao Li’s *Riemann–Roch for function fields*, revision `dbca5beed1da77e2ecd1eec207d0451fa57e8aa6`. They retain the upstream copyright, Apache-2.0 license, and individual modification notices. The accompanying README describes the port and the generalization of the bounded-defect theorem. [Provenance and changes](HereditaryAtomicity/ThirdParty/RiemannRoch/README.md) · [Apache-2.0 license](HereditaryAtomicity/ThirdParty/RiemannRoch/LICENSE)

Three modules adapt the Bombieri–Stepanov estimates from AxiomMath/Stacks at revision `012108f61d7f92a6ffc35ec3f263b6da5d438125`, under Apache-2.0. `StepanovBasic` and `StepanovUpperBound` port the corresponding lemmas to the package namespace and toolchain. `StepanovUnequal` generalizes the upper bound to unequal factors in the Frobenius exponent. [Upstream modules](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/NumberTheory/BombieriStepanov) · [StepanovBasic](HereditaryAtomicity/PrimeCounterexample/StepanovBasic.lean) · [StepanovUpperBound](HereditaryAtomicity/PrimeCounterexample/StepanovUpperBound.lean) · [StepanovUnequal](HereditaryAtomicity/PrimeCounterexample/StepanovUnequal.lean) · [Apache-2.0 license](HereditaryAtomicity/ThirdParty/RiemannRoch/LICENSE)

## Dependencies fetched by Lake

The formalization uses Lean 4.34.1 and mathlib. Lake fetches the following libraries at the revisions recorded in [the dependency manifest](lake-manifest.json). Their licenses apply to the corresponding upstream libraries.

| Library | Upstream license at the pinned revision |
| --- | --- |
| mathlib | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE) |
| plausible | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/118aa17ee84656b8bd727fef7c458ee8c833385c/LICENSE) |
| LeanSearchClient | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/ddf04cf3949fa556442341e87d47f9f6e6074707/LICENSE) |
| importGraph | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e928b72544873815af278d38681b31c0293588e3/LICENSE) |
| proofwidgets | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/106ff4fafc74ef4ac99d81dbf3ab399118f497a5/LICENSE) |
| aesop | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/355695d523e41d0554926416cba2a2b3544fbbc9/LICENSE) |
| Qq | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259/LICENSE) |
| batteries | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f2effa3d803fda822b1f97b806c47cf2adfbcbc2/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204/LICENSE) |

The Lean compiler and its bundled libraries are distributed separately. [Lean 4 license](https://github.com/leanprover/lean4/blob/v4.34.1/LICENSE)
