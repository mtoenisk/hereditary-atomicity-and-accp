import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRequests
import HereditaryAtomicity.PrimeCounterexample.MixedRoundDivisorProperties
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRefinement

/-! # Actual flat, étale, and small-element estimates on balanced refinements -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedPrincipalSize MixedCommonImage
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
    (F : FixedSeed p S s) (u : Fin s → S) {Z : State p S i} (P : Refinement Z)
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "G" => Stage Ω Z.A
local notation "H" => Stage Ω P.ring

omit [Algebra (ZMod p) U] [Algebra.FiniteType ℤ S] in
/-- An actual balanced repair is unramified on each affine divisor; every
element outside the previous ring has size at least one. -/
theorem refinement_of_balanced_model (v : F.Witness Z u) {w : Z.A} {L : ℕ} (h : BalancedModel F u P v w L) :
    let := F.ambientSeed
    Run.RefinementDivisorRound (F.fixedCarrier Z) (F.fixedCarrier P.enlarge) := by
  let := F.ambientSeed
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing R) (FractionRing G) := FixedSeed.fractionAlgebra R G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.separable
  let : Algebra R H := F.algebra P.enlarge
  let : FaithfulSMul R H := F.faithful P.enlarge
  let : Algebra (FractionRing R) (FractionRing H) := FixedSeed.fractionAlgebra R H
  let : IsScalarTower Ω R H := F.tower P.enlarge
  let := Refinement.stageAlgebra P
  let : FaithfulSMul G H := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun _ _ he => Subtype.ext (congrArg (fun z : H => (z : U)) he)
  let : IsScalarTower R G H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower Ω G H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨step,⟨η⟩⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,gap⟩ := MixedCommonBoundary.balanced_in_model v.boundary.choose v.boundary.choose_spec.1
    (oldMap Ω Z.A w) step η
  obtain ⟨_,_,_,_,etale,_⟩ := step
  let := etale
  let : Algebra.Etale G H := Algebra.Etale.of_equiv η
  have le : F.fixedCarrier Z ≤ F.fixedCarrier P.enlarge := Algebra.adjoin_mono («R» := Ω) P.inc
  apply Run.RefinementDivisorRound.of_gap _ _ le
  · change (algebraMap G H).Etale
    exact RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale G H)
  intro _ _ _ g hg
  obtain ⟨a,ha⟩ := gap g hg
  have he : (a : U) = (g : U) := congrArg (fun z : H => (z : U)) ha
  exact he ▸ a.property

omit [Algebra (ZMod p) U] [Algebra.FiniteType ℤ S] in
/-- A balanced factor cover preserves the original seed hypersurface
as a reduced divisor in its actual geometric realization. -/
theorem balanced_seed_radical (v : F.Witness Z u) {w : Z.A} {L : ℕ}
    (h : BalancedModel F u P v w L) (z : Seed (Fin (s+1)) (ZMod p))
    (hz : IsRadical (F.primePolynomialMap Z z)) : IsRadical (F.primePolynomialMap P.enlarge z) := by
  let := Refinement.stageAlgebra P
  obtain ⟨step,⟨η⟩⟩ := h
  obtain ⟨_,_,fr,fi,et,_⟩ := step
  let := fr
  let := fi
  let := et
  let : Module.Free G H := Module.Free.of_equiv η.toLinearEquiv
  let : Module.Finite G H := Module.Finite.equiv η.toLinearEquiv
  let : Algebra.Etale G H := Algebra.Etale.of_equiv η
  have hr := IdealEndpointUnion.map_isRadical_of_finite_projective_etale (B := H)
    (Ideal.span {F.primePolynomialMap Z z}) (isRadical_iff_span_singleton.mp hz)
  let target : H := F.primePolynomialMap P.enlarge z
  have eq : algebraMap G H (F.primePolynomialMap Z z) = target := Subtype.ext rfl
  change IsRadical target
  rw [← eq]
  apply isRadical_iff_span_singleton.mpr
  simpa only [Ideal.map_span,Set.image_singleton] using hr

omit [CharP U p] [Algebra (ZMod p) U] [Algebra.FiniteType ℤ S] in
theorem refinement_of_identity (Z : State p S i) :
    let := F.ambientSeed
    Run.RefinementDivisorRound (F.fixedCarrier Z) (F.fixedCarrier (Refinement.identity Z).enlarge) := by
  let := F.ambientSeed
  rw [Refinement.enlarge_id]
  exact Run.RefinementDivisorRound.refl _

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
