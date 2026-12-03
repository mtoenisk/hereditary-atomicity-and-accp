import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticFractionSteps
import HereditaryAtomicity.PrimeCounterexample.MixedRegularPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedRunGeometricFibres
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn

/-! # Geometric policy certificates on each actual arithmetic round -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedOrdinarySuccessor MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
  (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ]
  (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
  (marks : ∀ j (Z : State p S j), F.WitnessWithConstants u Z → Finset (Z.A →+* ConstantClosure p))

variable (V : CertifiedRun (F.regularPolicy u a ha marks))

theorem CertifiedRun.boundedTags_of_regularPolicy (i : ℕ) : V.BoundedTags i :=
  F.ordinary_tag_bound u a ha V i

private theorem regular_arithmetic_step (i : ℕ) :
    (V.round i).prep.modelData.ArithmeticStep (V.round i).chosen.geometricCubic ∧
      SeparableInclusion (V.round i).chosen.inc := by
  let Z := V.state i
  let Y := (V.round i).chosen
  let v := V.witness i
  let R := Seed (Fin (s+1)) (ConstantClosure p)
  let A := MixedCommonImage.Stage (ConstantClosure p) Z.A
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let : Algebra (FractionRing R) (FractionRing A) := FixedSeed.fractionAlgebra R A
  let := v.normal
  let := v.finite
  let := v.separable
  let q := above (IsDiscreteValuationRing.maximalIdeal
    (BoundaryBase (Fin (s+1)) (ConstantClosure p) (K := FractionRing R))) v.boundary.choose
  have gate : F.certifiesOpen u v.toGeometry (V.round i).prep (V.round i).H := by
    rw [V.open_eq i]
    exact (V.ready i).choose_spec.2
  obtain ⟨had,_,hn⟩ := gate
  have n := hn Y.geometricCubic Y.onOpen
  refine ⟨⟨n.domain,n.normal,n.finite,n.free,n.rank⟩,?_⟩
  let : Algebra Z.A Y.A := (Subring.inclusion Y.inc).toAlgebra
  let : FaithfulSMul Z.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subring.inclusion_injective Y.inc)
  exact separableInclusion_of_fractionAlgebra Y.inc rfl (Y.arithmetic_successor q v.tensor had n).2.2

theorem CertifiedRun.ordinaryStep_of_regularPolicy (i : ℕ) :
    (V.round i).prep.modelData.ArithmeticStep (V.round i).chosen.geometricCubic :=
  (regular_arithmetic_step F u a ha marks V i).1

theorem CertifiedRun.separable_of_regularPolicy (i : ℕ) :
    SeparableInclusion (V.round i).chosen.inc :=
  (regular_arithmetic_step F u a ha marks V i).2

theorem CertifiedRun.ordinaryFibres_of_regularPolicy : V.OrdinaryFibres :=
  V.toRun.ordinaryFibres_of_models (V.ordinaryStep_of_regularPolicy F u a ha marks)

theorem CertifiedRun.initialProjection_of_regularPolicy : Run.EndpointProjection (V.state 0) u := by
  let := F.algebra (V.state 0)
  let := F.faithful (V.state 0)
  let := F.tower (V.state 0)
  let := (V.witness 0).projection
  exact Algebra.IsIntegral.of_finite _ _

theorem CertifiedRun.normal_of_regularPolicy (i : ℕ) : IsIntegrallyClosed (V.ring i) := by
  let := F.algebra (V.state i)
  let := F.faithful (V.state i)
  let := F.tower (V.state i)
  exact (V.state i).normal_of_geometric (V.witness i).tensor (V.witness i).normal

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
