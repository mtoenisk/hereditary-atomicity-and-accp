import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySuccessor
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryProtected
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryPoints

/-! # A protected ordinary round from the arithmetic estimate -/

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

/-- One full ordinary round, starting from a smooth preceding stage and the
closed-point arithmetic estimate. The old differential, pole and one
geometric zero determine a successor that retains every prescribed finite
test together with the affine model used for lifts and separations. -/
theorem exists_ordinary_round [Algebra.Smooth (ZMod p) S.ring]
    (v : Valuation (FractionRing S.ring) ℤᵐ⁰)
    (hP : 0 < (v (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log)
    (hde : KaehlerDifferential.D (ZMod p) S.ring S.endpoint ≠ 0)
    (hrad : (Ideal.span {S.endpoint}).IsRadical)
    (φ : S.ring →+* AlgebraicClosure (ZMod p)) (hφ : φ S.endpoint = 0)
    (hsu : ∀ (q : Ideal S.ring) (hq : q.IsMaximal), ClosedPointHsuEstimate p q hq)
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (hFrob : ∀ z ∈ twists, z ^ p ∈ twists)
    (hinv : ∀ z ∈ twists, z⁻¹ ∈ twists) (round : ℕ) :
    ∃ Z : Finset (Ideal S.ring), (∀ q ∈ Z, q.IsMaximal) ∧
      (∀ q : Ideal S.ring, q.IsMaximal → S.endpoint ∈ q ∨ CriticalAtIdeal (ZMod p) q S.endpoint → q ∈ Z) ∧
      (∀ q ∈ CurveSeed.pointsOverDegreeLE p S.ring round, q ∈ Z) ∧
      ∃ (Q : CurveEquation p S.endpoint v (Function.Embedding.subtype fun q => q ∈ Z) twists round)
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
  obtain ⟨Q⟩ := exists_curveEquation S.endpoint v hP I hI (fun i => hsu _ (hI i))
    twists hFrob hinv round
  exact ⟨Z, hZ, hc, hbounded, Q, Q.exists_ordinary_successor S hP hI
    (fun q hq h => ⟨⟨q,hc q hq h⟩,rfl⟩) hrad φ hφ⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
