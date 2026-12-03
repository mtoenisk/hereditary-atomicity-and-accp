import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import HereditaryAtomicity.PrimeCounterexample.MixedResidueCoefficientBaseChange

/-! # Specialization of the four-variable chart over a growing residue field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedCoefficientComparison

open Polynomial MixedOrbitRootFrobenius MixedSpecialization MixedTangentLineMap
open scoped Polynomial

variable {K E F L H Ω J : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
  [Field F] [Fintype F] [Algebra K F] [Field L] [Finite L] [Algebra K L] [Algebra L E]
  [IsScalarTower K L E] [Field H] [Finite H] [Algebra F H] [Algebra L H]
  [Field Ω] [Algebra E Ω] [Algebra H Ω] [Algebra F Ω] [IsScalarTower F H Ω]
  [Fintype J]

/-- Specializing a numbered geometric factor at four F-valued parameters
equals specializing the original graph and then taking its matching
residue conjugate over F. -/
theorem universalTagged_specialization
    (hcomp : ∀ t : L, algebraMap E Ω (algebraMap L E t) = algebraMap H Ω (algebraMap L H t))
    {r : ℕ} (hr : Module.finrank K L = r+1) (hr' : Module.finrank F H = r+1)
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) (j : Fin (r+1))
    (e w : L) (h : J → L) (slot : J → ℕ) (m n : ℕ) (a : Fin 4 → F)
    (c : MvPolynomial (Fin 4) E →+* Ω) (hC : c.comp MvPolynomial.C = algebraMap E Ω)
    (hX : ∀ i, c (MvPolynomial.X i) = algebraMap F Ω (a i)) :
    let σ := frobeniusLabelsOfRank K L hr j
    let τ := frobeniusLabelsOfRank F H hr' j
    let u := (algebraMap L E).comp σ.toRingHom
    let f := algebraMap L H
    let G := taggedGraph (f e) (f w) (f ∘ h) slot m n
    let p := MixedOrdinary.cubic (a 0) (a 1) (a 2) (a 3)
    (universalTagged (u e) (u w) (u ∘ h) slot m n).map c =
      (((G.eval (p.map (algebraMap F H))).map τ.toRingHom).map (algebraMap H Ω)) := by
  let σ := frobeniusLabelsOfRank K L hr j
  let τ := frobeniusLabelsOfRank F H hr' j
  let u := (algebraMap L E).comp σ.toRingHom
  let f := algebraMap L H
  let z := (algebraMap H Ω).comp τ.toRingHom
  have coeff (t : L) : algebraMap E Ω (u t) = z (f t) :=
    MixedResidueCoefficientBaseChange.numberedLabel_common hcomp hr hr' hN j t
  have hz : z.comp (algebraMap F H) = algebraMap F Ω := RingHom.ext fun t => by
    change algebraMap H Ω (τ (algebraMap F H t)) = _
    rw [τ.commutes, ← IsScalarTower.algebraMap_apply]
  let p := MixedOrdinary.cubic (a 0) (a 1) (a 2) (a 3)
  change (universalTagged (u e) (u w) (u ∘ h) slot m n).map c = _
  rw [universalTagged_map, hC, map_taggedGraph, Polynomial.map_map,
    ← map_mapRingHom_eval_map, map_taggedGraph, Polynomial.map_map]
  change (taggedGraph (algebraMap E Ω (u e)) (algebraMap E Ω (u w))
    ((algebraMap E Ω) ∘ (u ∘ h)) slot m n).eval _ =
    (taggedGraph (z (f e)) (z (f w)) (z ∘ (f ∘ h)) slot m n).eval
      (p.map (z.comp (algebraMap F H)))
  rw [coeff, coeff, show (algebraMap E Ω) ∘ (u ∘ h) = z ∘ (f ∘ h) from funext fun t => coeff (h t),
    hz]
  congr 1
  simp [p, MixedOrdinary.cubic, hX]

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedCoefficientComparison
