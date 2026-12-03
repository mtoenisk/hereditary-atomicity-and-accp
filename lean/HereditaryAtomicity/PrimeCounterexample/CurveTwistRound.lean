import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryRound
import HereditaryAtomicity.PrimeCounterexample.CurvePointSeparation

/-! # Choosing the finite twist field before the ordinary exponents -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation
open scoped WithZero

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (CurveSeed.Ring p) Ω]
  [FaithfulSMul (CurveSeed.Ring p) Ω] [CharP Ω p] [IsSepClosed Ω]
attribute [local instance] FractionRing.liftAlgebra
variable [Algebra.IsSeparable (FractionRing (CurveSeed.Ring p)) Ω]
variable (S : Stage (CurveSeed.Ring p) Ω p)

local instance : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance : Algebra (ZMod p) S.ring := ZMod.algebra _ _

/-- Fix the protected fibres, one finite field containing all their coordinate
values, and all bounded-power twists in that order. The coefficient choice then
produces an actual embedded successor with the exclusions for this field. -/
theorem exists_ordinary_round_with_twist_field [Algebra.Smooth (ZMod p) S.ring]
    (v : Valuation (FractionRing S.ring) ℤᵐ⁰)
    (hP : 0 < (v (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log)
    (hde : KaehlerDifferential.D (ZMod p) S.ring S.endpoint ≠ 0)
    (hrad : (Ideal.span {S.endpoint}).IsRadical)
    (φ : S.ring →+* AlgebraicClosure (ZMod p)) (hφ : φ S.endpoint = 0)
    (hsu : ∀ (q : Ideal S.ring) (hq : q.IsMaximal), ClosedPointHsuEstimate p q hq)
    (round : ℕ) :
    ∃ Z : Finset (Ideal S.ring), (∀ q ∈ Z, q.IsMaximal) ∧
      (∀ q : Ideal S.ring, q.IsMaximal → S.endpoint ∈ q ∨ CriticalAtIdeal (ZMod p) q S.endpoint → q ∈ Z) ∧
      (∀ q ∈ CurveSeed.pointsOverDegreeLE p S.ring round, q ∈ Z) ∧
      ∃ (K : Subfield (AlgebraicClosure (ZMod p))) (_ : Fintype K),
      (∀ j : Z, ∀ f : S.ring →+* AlgebraicClosure (ZMod p),
        RingHom.ker f = j.val → ∀ a, f a ∈ K) ∧
      ∃ (Q : CurveEquation p S.endpoint v (Function.Embedding.subtype fun q => q ∈ Z)
        (boundedPowerTwists K (AlgebraicClosure (ZMod p)) round) round)
        (T : Stage (CurveSeed.Ring p) Ω p), S.Ordinary T ∧
      ∃ f : Q.affine ≃ₐ[CurveSeed.Ring p] T.ring,
        f (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint ∧
        f (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio ∧
        (∀ a : S.ring, (f (algebraMap S.ring Q.affine a) : Ω) = a) ∧
        (Ideal.span {T.endpoint}).IsRadical ∧ Algebra.Smooth (ZMod p) Q.affine := by
  classical
  have he : S.endpoint ≠ 0 := fun h => by simp [h] at hP
  let := S.finite
  let : Ring.DimensionLEOne S.ring := Ring.DimensionLEOne.of_isIntegral (CurveSeed.Ring p) S.ring
  let : IsDedekindDomain S.ring := isDedekindDomain_of_smooth_curve (ZMod p) S.ring
  let := artinian_endpoint_quotient S.ring he
  obtain ⟨Z, hZ, hc, hbounded⟩ := exists_protected_list p S.ring S.endpoint he hde round
  let I := Function.Embedding.subtype fun q : Ideal S.ring => q ∈ Z
  have hI (i : Z) : (I i).IsMaximal := hZ i i.property
  let : IsScalarTower (ZMod p) (CurveSeed.Ring p) S.ring :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.FiniteType (ZMod p) S.ring :=
    Algebra.FiniteType.trans (S := CurveSeed.Ring p) inferInstance inferInstance
  obtain ⟨K, hK, hvalues⟩ := exists_finite_coordinate_field p I hI
  let inst : Fintype K := @Fintype.ofFinite K hK
  let twists := boundedPowerTwists K (AlgebraicClosure (ZMod p)) round
  have hFrob : ∀ z ∈ twists, z ^ p ∈ twists :=
    fun _ h => pow_mem_boundedPowerTwists h p
  have hinv : ∀ z ∈ twists, z⁻¹ ∈ twists :=
    fun _ h => inv_mem_boundedPowerTwists h
  obtain ⟨Q⟩ := exists_curveEquation S.endpoint v hP I hI (fun i => hsu _ (hI i))
    twists hFrob hinv round
  exact ⟨Z, hZ, hc, hbounded, K, inst, hvalues, Q, Q.exists_ordinary_successor S hP hI
    (fun q hq h => ⟨⟨q,hc q hq h⟩,rfl⟩) hrad φ hφ⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
