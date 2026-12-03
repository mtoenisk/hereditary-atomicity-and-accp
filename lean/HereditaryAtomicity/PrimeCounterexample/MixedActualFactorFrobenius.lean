import HereditaryAtomicity.PrimeCounterexample.MixedComponentFrameCoordinates
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

/-! # Frobenius on the actual numbered conjugate factors

A root of a conjugate factor is carried by qth power to a root of the next
factor. This bijection is valid even before all roots split, by applying
the inverse Frobenius to the target. On the split squarefree locus all
conjugate factors admit the required numberings by their geometric degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial Module MixedOrbitRootFrobenius MixedOrbitRootLabels MixedFrobeniusDensity
open scoped Polynomial
open Fin.NatCast
noncomputable section

variable {F H Ω : Type*} [Field F] [Fintype F] [Field H] [Finite H] [Algebra F H]
    [Field Ω] [Fintype Ω] [Algebra F Ω] [Algebra H Ω]

/-- The actual relative Frobenius is a bijection between the roots of the
polynomials at adjacent residue labels, with no splitting assumption. -/
def factorFrobenius {r : ℕ} (hr : finrank F H = r+1) (Q : H[X]) (j : Fin (r+1)) :
    (Q.map (frobeniusLabelsOfRank F H hr j).toRingHom).rootSet Ω ≃
      (Q.map (frobeniusLabelsOfRank F H hr (j+1)).toRingHom).rootSet Ω := by
  let σ := frobeniusLabelsOfRank F H hr j
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  have hf (x : Ω) : aeval (τ x) (Q.map (frobeniusLabelsOfRank F H hr (j+1)).toRingHom) =
      τ (aeval x (Q.map σ.toRingHom)) := by
    rw [frobeniusLabelsOfRank_succ]
    change aeval (x ^ Fintype.card F) _ = (aeval x (Q.map σ.toRingHom)) ^ Fintype.card F
    rw [Fintype.card_eq_nat_card]
    exact aeval_conjugate_qpow (K := F) Q σ x
  refine τ.toEquiv.subtypeEquiv ?_
  intro x
  rw [mem_rootSet, mem_rootSet]
  simp only [ne_eq, Polynomial.map_eq_zero]
  exact and_congr_right fun _ => by
    change aeval x (Q.map σ.toRingHom) = 0 ↔ aeval (τ x) _ = 0
    rw [hf]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact τ.injective (h.trans (map_zero τ).symm)

@[simp] theorem factorFrobenius_apply {r : ℕ} (hr : finrank F H = r+1) (Q : H[X]) (j : Fin (r+1))
    (x : (Q.map (frobeniusLabelsOfRank F H hr j).toRingHom).rootSet Ω) :
    (factorFrobenius hr Q j x : Ω) = (x : Ω) ^ Fintype.card F := rfl

variable [FiniteDimensional F H] [IsScalarTower F H Ω]

/-- Splitting of the squarefree descended orbit yields an ordering of every
individual conjugate factor by the fixed geometric sheet degree. -/
def conjugateRootNumbering {P : F[X]} {Q : H[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    (hΩ : (P.map (algebraMap F Ω)).Splits) {r d : ℕ} (hr : finrank F H = r+1)
    (hd : Q.natDegree = d) (j : Fin (r+1)) :
    Fin d ≃ (Q.map (frobeniusLabelsOfRank F H hr j).toRingHom).rootSet Ω :=
  frameEquivFactorRoots hf hs hr (numberedRootFrameOfDegree hf hs hΩ hr hd) j

end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
