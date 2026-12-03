# Hereditary atomicity without ACCP in every prime characteristic

For every prime $p$, there is a one-dimensional integrally closed domain $D$ of characteristic $p$ in which every unital subring is atomic, yet $D$ has an infinite strictly ascending chain of principal ideals. The construction has constant field exactly $\mathbb F_p$. Further examples realize distinct factorization properties in every positive finite dimension. Lean proves the following existence and classification results. [Fixed-field existence theorem](FixedCurveEndpointConclusion.lean)

A domain is **atomic** if every nonzero nonunit is a finite product of irreducibles. It is **hereditarily atomic** if this holds inside every unital subring, using that subring’s own units and irreducibles. **ACCP** is the ascending chain condition on principal ideals. In Lean it is expressed by `WfDvdMonoid`. Since $D$ is one of its own subrings, the curve below gives a negative answer in every prime characteristic to the question whether hereditary atomicity implies hereditary ACCP.

## The fixed-field curve

There is a transcendental element $z\in D$ such that $D$ is integral over $\mathbb F_p[z]$. The elements of $\operatorname{Frac}(D)$ algebraic over $\mathbb F_p$ are exactly $\mathbb F_p$, and the units of $D$ are exactly $\mathbb F_p^\times$. The witness includes nonzero nonunits $e_i,y_i$ with $e_0=z$ and $e_i=e_{i+1}y_i$. Thus

$$
zD=e_0D\subsetneq e_1D\subsetneq e_2D\subsetneq\cdots .
$$

The same $D$ satisfies weak ACCP and remains an integrally closed domain after every algebraic extension of its constant field. If a subring $S\subseteq D$ fails ACCP, then for each $a\in D$ there is an $n\geq 0$ such that $a^{p^n}\in S$. The exponent may depend on $S$ and $a$. Consequently $D$ is integral over $S$, the extension of fraction fields is purely inseparable, and $\operatorname{Spec}D\to\operatorname{Spec}S$ is a universal homeomorphism. [Curve properties and consequences for subrings](FixedFieldCurve.lean) · [Extension of constants](FixedCurveEndpointConclusion.lean)

The theorem also exhibits two subrings with the same fraction field as $D$. In $D^p+\bigcup_{i\geq 0}e_i^pD$, the elements $z^p$ and $z^{p+1}$ have no maximal common divisor. In $\mathbb F_p+e_1D$, every unital subring satisfies ACCP. [The two birational subrings](CurveFixedExamples.lean) · [Definition of the first subring](BirationalWitness.lean)

## Three normal examples in every positive dimension

Fix a prime $p$ and an integer $r\geq 1$. Each row gives a hereditarily atomic, integrally closed domain $D$ of characteristic $p$ with both Krull dimension and $\operatorname{trdeg}_{\mathbb F_p}\operatorname{Frac}(D)$ equal to $r$.

| Construction | Factorization in $D$ | Witness |
| --- | --- | --- |
| One endpoint | Weak ACCP and failure of ACCP | A strict chain starts at the first polynomial coordinate. Every subring failing ACCP contains a Frobenius power of each element of $D$ and itself has dimension and transcendence degree $r$. [One-endpoint theorem](MixedAllRanksExamples.lean) · [Initial coordinate](MixedFairCounterexample.lean) |
| Two endpoints | Strong atomicity and failure of weak ACCP | The comaximal elements $z$ and $z-1$ each start a strict chain. Every finite subset containing a nonzero element has a maximal common divisor in $D$. [Two-endpoint theorem](TwoEndpointPositiveDimensionExamples.lean) |
| A marked ideal | Failure of strong atomicity and weak ACCP | Two nonzero elements $t,s$ generate a radical invertible ideal and have no maximal common divisor in $D$. [Marked-ideal theorem](IdealEndpointExample.lean) |

Here **strong atomicity** means atomicity together with existence of a maximal common divisor for each pair of nonzero elements. A common divisor is maximal when the residuals after division have only units as common divisors. A domain satisfies **weak ACCP** if it is atomic and every finite nonempty family of nonzero elements admits a common divisor such that at least one residual starts no infinite strictly ascending chain of principal ideals.

In the one-endpoint example, write $z=e_0$ for the first coordinate. The subring $S=D^p+\bigcup_i e_i^pD$ has fraction field $\operatorname{Frac}(D)$ and normalization $D$. It too has dimension $r$ and is hereditarily atomic. Its elements $z^p$ and $z^{p+1}$ have no maximal common divisor in $S$. [Birational subring of the one-endpoint domain](MixedEndpointBirational.lean)

For the one-endpoint example in dimension one, every integrally closed subring satisfies weak ACCP. The integrally closed subrings failing ACCP are precisely the images $D^{p^b}$ of the iterates of Frobenius, with a unique $b\geq 0$ for each such subring. [Classification on the selected curve](MixedAllRanksExamples.lean)

For the marked pair the theorem determines *all* common divisors. They are precisely

$$
c\prod_{i\in I}y_i,
\qquad c\in K^\times,\quad I\subseteq\mathbb N\text{ finite},
$$

where $K$ is the designated coefficient field in $D$ and each selected index occurs once. After any common division, both residuals start strict infinite chains and still share a nonunit divisor. The one-endpoint and marked-ideal examples remain integrally closed domains after every algebraic extension of their respective coefficient fields. [Marked pair and scalar extensions](IdealEndpointExample.lean) · [One-endpoint scalar extensions](MixedAllRanksExamples.lean)

## A nonnormal curve with hereditary weak ACCP

For every prime $p$ there is also a one-dimensional **nonnormal** domain $D$ of characteristic $p$ whose fraction field is countable, perfect, and of transcendence degree one over $\mathbb F_p$. Every unital subring of $D$ satisfies weak ACCP, although $D$ has an explicit infinite strictly ascending chain of principal ideals. For each subring $S$ failing ACCP and each $a\in D$, some $a^{p^n}$ belongs to $S$. All these assertions concern the same domain. [Nonnormal curve theorem](NonnormalCounterexample.lean)

## Use the theorems in Lean

This example extracts the headline counterexample for an arbitrary prime. The fields of `properties` give normality, hereditary atomicity and failure of ACCP for the same `D`.

```lean
import HereditaryAtomicity.PrimeCounterexample.FixedCurveEndpointConclusion

open HereditaryAtomicity.PrimeCounterexample
open scoped MixedPrimeAlgebra

example (p : ℕ) [Fact p.Prime] :
    ∃ D : Subalgebra (CurveSeed.Ring p) (CurveSchedule.CommonField p),
      IsIntegrallyClosed D ∧ Factorization.IsHereditarilyAtomic D ∧ ¬ WfDvdMonoid D := by
  obtain ⟨D, e, y, properties, _⟩ := exists_fixedFieldCurve_with_endpointConclusion p
  let : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) D := ZMod.algebra D p
  exact ⟨D, properties.normal, properties.hereditarilyAtomic, properties.not_accp⟩
```

The following declaration names are relative to `HereditaryAtomicity.PrimeCounterexample`. Each source file in the table can be imported directly.

| Source module | Existence theorem |
| --- | --- |
| [FixedCurveEndpointConclusion](FixedCurveEndpointConclusion.lean) | `exists_fixedFieldCurve_with_endpointConclusion` |
| [MixedAllRanksExamples](MixedAllRanksExamples.lean) | `MixedAdaptiveTower.PolynomialSeed.exists_positive_dimension_example` |
| [TwoEndpointPositiveDimensionExamples](TwoEndpointPositiveDimensionExamples.lean) | `TwoEndpointTower.Adaptive.PolynomialSeed.exists_positive_dimension_two_endpoint_example` |
| [IdealEndpointExample](IdealEndpointExample.lean) | `IdealEndpointAdaptiveTower.MarkedSeed.exists_normal_hereditarilyAtomic_no_maximal_common_divisor` |
| [NonnormalCounterexample](NonnormalCounterexample.lean) | `CommonDivisorCover.exists_nonnormal_hereditary_weakACCP` |

The marked-ideal declaration takes a parameter $d\geq 0$ and constructs dimension $d+1$. To check an example, save it as `Example.lean` and run `lake env lean Example.lean` from the package directory. For the complete build and transitive axiom audit, run `lake exe cache get` followed by `bash scripts/check.sh`. The public client applies all five theorems and specializes them at small primes and dimensions. [Lean client](../../examples/PrimeCharacteristic.lean)

The package uses Lean 4.34.1 and the mathlib revision pinned in its manifest. The axiom audit permits `propext`, `Classical.choice`, and `Quot.sound`.

## Credits and citation

GPT-6 Astra found an initial prime-characteristic construction. Claude Fable 5.2 and Claude Opus 5.5 developed the fixed-prime-field construction. Codex implemented the Lean formalization. The function-field proofs use a subset of Guanghao Li’s Riemann–Roch library, and the finite-field point bounds use adaptations of AxiomMath/Stacks. [Riemann–Roch sources and license](../ThirdParty/RiemannRoch/README.md) · [Stepanov source attribution](StepanovBasic.lean)

To cite a result, give the package name *Hereditary Atomicity and ACCP*, the tag `lean-v1.1.0` or the exact Git commit you used, and the Lean declaration name from the table.
