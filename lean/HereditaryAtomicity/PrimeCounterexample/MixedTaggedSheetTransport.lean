import HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart
import HereditaryAtomicity.PrimeCounterexample.MixedRotationConjugacy
import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootFrobenius

/-! # Frobenius transport on the conjugate tagged factors and their sheets -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

open Polynomial MixedFrobeniusDensity MixedChebotarevTwists MixedOrbitRootFrobenius
open MixedLabelledRootAlgebra MixedSemilinearLabelledChart
open scoped Polynomial

variable {I : Type*} (r d : I → ℕ)

abbrev Label := Σ i, Fin (r i + 1)
abbrev Numbers := Σ i, Fin (r i + 1) × Fin (d i)

def nextLabel : Equiv.Perm (Label r) :=
  Equiv.Perm.sigmaCongrRight fun i => Equiv.addRight (1 : Fin (r i + 1))

def cyclicEdges {d r : ℕ} : Fin (r + 1) → Equiv.Perm (Fin d) :=
  Fin.snoc (fun _ => 1) (finRotate d)

/-- The arithmetic permutation used in the exact frame count. -/
def nextNumber (w : ∀ i, Coset (d i) (r i)) : Equiv.Perm (Numbers r d) :=
  Equiv.Perm.sigmaCongrRight fun i => stepPerm (w i)

section Polynomials

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (P : Label r → R[X]) (degree : ∀ j, (P j).natDegree = d j.1)

def number : Sheet P ≃ Numbers r d where
  toFun s := ⟨s.1.1, s.1.2, Fin.cast (degree s.1) s.2⟩
  invFun s := ⟨⟨s.1,s.2.1⟩, Fin.cast (degree ⟨s.1,s.2.1⟩).symm s.2.2⟩
  left_inv := by rintro ⟨⟨i,j⟩,a⟩; simp
  right_inv := by rintro ⟨i,j,a⟩; simp

variable (φ : R ≃ₐ[K] R) (hP : ∀ j, (P j).map φ.toRingHom = P (nextLabel r j))
    (w : ∀ i, Coset (d i) (r i))

/-- The change of root numbering which pairs the conjugate factors. -/
def transport : Transport P φ where
  label := nextLabel r
  sheet j := (((finCongr (degree j)).trans (w j.1 j.2)).trans
    (finCongr (degree (nextLabel r j)).symm)).toEmbedding
  factor := hP

theorem number_next (s : Sheet P) :
    number r d P degree ((transport r d P degree φ hP w).nextSheet s) =
      nextNumber r d w (number r d P degree s) := by
  obtain ⟨⟨i,j⟩,a⟩ := s
  change (⟨i,j+1, Fin.cast (degree ⟨i,j+1⟩) (Fin.cast (degree ⟨i,j+1⟩).symm (w i j (Fin.cast (degree ⟨i,j⟩) a)))⟩ : Numbers r d) =
    ⟨i,j+1,w i j (Fin.cast (degree ⟨i,j⟩) a)⟩
  simp

theorem transport_period {M : ℕ} (hm : (nextNumber r d w) ^ M = 1) :
    (transport r d P degree φ hP w).nextSheet^[M] = id := by
  funext s
  apply (number r d P degree).injective
  have comm : Function.Semiconj (number r d P degree)
      (transport r d P degree φ hP w).nextSheet (nextNumber r d w) := fun s => number_next r d P degree φ hP w s
  have h := comm.iterate_right M s
  rw [Equiv.Perm.iterate_eq_pow, hm] at h
  exact h

end Polynomials

section Constants

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Finite (L i)]
    [∀ i, Algebra (L i) E]
    (hr : ∀ i, Module.finrank K (L i) = r i + 1)

/-- A coefficient in its numbered conjugate in a single common field. -/
def conjugate (v : (i : I) → L i) (j : Label r) : E :=
  algebraMap (L j.1) E (frobeniusLabelsOfRank K (L j.1) (hr j.1) j.2 (v j.1))

theorem conjugate_next (v : (i : I) → L i) (j : Label r) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K E (conjugate r L hr v j) =
      conjugate r L hr v (nextLabel r j) := by
  obtain ⟨i,j⟩ := j
  unfold conjugate
  change _ = algebraMap (L i) E (frobeniusLabelsOfRank K (L i) (hr i) (j+1) (v i))
  rw [frobeniusLabelsOfRank_succ]
  change (_ ^ Fintype.card K) = algebraMap (L i) E (_ ^ Fintype.card K)
  exact (map_pow _ _ _).symm

end Constants
end HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport
