import HereditaryAtomicity.PrimeCounterexample.MixedPolynomialFactorization
import HereditaryAtomicity.PrimeCounterexample.MixedFairNormality

/-! # The positive-dimensional one-endpoint counterexample from the selected fair tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension
open MixedGeometricSeed MixedEndpoints MixedPoints
open scoped MixedPrimeAlgebra TensorProduct
variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

/-- The concrete subring in the common overfield, with all scalar
actions fixed. Downstream clients can use its carrier directly. -/
abbrev selectedFairRing : Subring U := (selectedFairTower p s).unionRing

/-- In every positive dimension, the selected arithmetic union is
hereditarily atomic and weak ACCP, and its endpoint chain witnesses
failure of ACCP. Its non-ACCP subrings have full dimension. -/
theorem selected_fair_conclusion :
    Conclusion p (s+1) (selectedFairTower p s).unionRing (selectedFairTower p s).e :=
  fair_conclusion p s (policy_count _)

/-- The distinguished first element is the first polynomial coordinate
in the explicit common overfield. -/
theorem selected_fair_seed_coordinate :
    ((selectedFairTower p s).e 0 : U) = (coordinate p s 0 : U) := by
  obtain ⟨initial,_⟩ := selectedFairTower_spec p s
  change (((selectedFairTower p s).state 0).endpoint : U) = _
  rw [initial]
  rfl

/-- Each displayed strict inclusion is witnessed by the named nonzero
nonunit ratio in the same arithmetic domain. -/
theorem selected_fair_chain_factors (i : ℕ) :
    let V := selectedFairTower p s
    V.e i ≠ 0 ∧ ¬ IsUnit (V.e i) ∧ V.y i ≠ 0 ∧ ¬ IsUnit (V.y i) ∧
      V.e i = V.e (i+1) * V.y i := by
  let V := selectedFairTower p s
  have nz : V.e i ≠ 0 := fun h => (V.state i).nonzero (congrArg Subtype.val h)
  have lt : (Ideal.span {V.e i} : Ideal V.unionRing) < Ideal.span {V.e (i+1)} :=
    (selected_fair_conclusion p s).chain (Nat.lt_succ_self i)
  refine ⟨nz,?_,right_ne_zero_of_mul ((V.split i) ▸ nz),?_,V.split i⟩
  · intro hu
    rw [Ideal.span_singleton_eq_top.mpr hu] at lt
    exact (not_lt_of_ge le_top) lt
  · intro hu
    apply lt.ne
    apply Ideal.span_singleton_eq_span_singleton.mpr
    rw [V.split i]
    exact (associated_mul_unit_right _ _ hu).symm

/-- All factorization, dimension, and normality assertions hold on the
same selected domain, including normality after any algebraic extension
of its final constant field. -/
theorem selected_fair_counterexample :
    let V := selectedFairTower p s
    let K := FinalConstants p V.C
    Conclusion p (s+1) V.unionRing V.e ∧ IsIntegrallyClosed V.unionRing ∧
      ∀ (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        IsDomain (L ⊗[K] V.unionRing) ∧ IsIntegrallyClosed (L ⊗[K] V.unionRing) :=
  ⟨selected_fair_conclusion p s,selected_fair_normal p s,fun L _ _ _ =>
    selected_fair_geometric_normal p s L⟩

/-- In the selected mixed example the explicit Frobenius subring has the
same dimension and transcendence degree. Its seed powers give a bad pair,
and its endpoint ideal is exactly its conductor into the ambient domain. -/
theorem selected_fair_birational :
    BirationalWitness.MixedProperties p (s+1) (selectedFairTower p s).e := by
  let V := selectedFairTower p s
  let : IsIntegrallyClosed V.unionRing := selected_fair_normal p s
  exact (selected_fair_conclusion p s).birational_properties V.y V.split
    (fun h => (V.state 0).nonzero (congrArg Subtype.val h))
    (fair_union_seed_radical p s (policy_count _))

open AlgebraicGeometry CategoryTheory in
/-- For every non-ACCP subring of this example the contraction of prime
ideals remains a homeomorphism after arbitrary base change. -/
theorem selected_subring_pullback_homeomorphism (S : Subring (selectedFairTower p s).unionRing)
    (hS : ¬ WfDvdMonoid S) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)) :
    IsHomeomorph (Limits.pullback.snd (Spec.map (CommRingCat.ofHom S.subtype)) g) :=
  isHomeomorph_pullback_of_elementwise_return S ((selected_fair_conclusion p s).powers S hS) g

/-- The factorization results for the ambient ring and its Frobenius
subring hold together with full constants and geometric normality. -/
theorem selected_example_with_subring :
    let V := selectedFairTower p s
    let K := FinalConstants p V.C
    CharP V.unionRing p ∧ Conclusion p (s+1) V.unionRing V.e ∧
      IsIntegrallyClosed V.unionRing ∧ FunctionField.IsFullConstantField K (FractionRing V.unionRing) ∧
      BirationalWitness.MixedProperties p (s+1) V.e ∧
      ∀ (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        IsDomain (L ⊗[K] V.unionRing) ∧ IsIntegrallyClosed (L ⊗[K] V.unionRing) :=
  ⟨inferInstance,selected_fair_conclusion p s,selected_fair_normal p s,
    selected_fair_full_constants p s,selected_fair_birational p s,
    fun L _ _ _ => selected_fair_geometric_normal p s L⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev selectedFairRing (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selectedFairRing p (s+1) hp

abbrev selected_fair_conclusion (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_conclusion p (s+1) hp

abbrev selected_fair_seed_coordinate (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_seed_coordinate p (s+1) hp

abbrev selected_fair_chain_factors (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_chain_factors p (s+1) hp

abbrev selected_fair_counterexample (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_counterexample p (s+1) hp

abbrev selected_fair_birational (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_birational p (s+1) hp

abbrev selected_subring_pullback_homeomorphism (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_subring_pullback_homeomorphism p (s+1) hp

abbrev selected_example_with_subring (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_example_with_subring p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
