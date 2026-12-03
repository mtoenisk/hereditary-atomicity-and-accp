import HereditaryAtomicity.PrimeCounterexample.HayesEulerIdentity
import HereditaryAtomicity.PrimeCounterexample.AffineFibreChoice
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Prescribed irreducibles over isomorphic finite fields -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Fintype K]

/-- Coefficientwise application of a field isomorphism identifies the actual
monic irreducibles with prescribed leading and trailing coefficients. -/
theorem prescribedIrreducibles_card_map (e : k ≃+* K) (N : ℕ) {l h : ℕ}
    (top : Fin l → k) (bottom : Fin h → k) :
    (prescribedIrreducibles N (fun j => e (top j)) (fun j => e (bottom j))).card =
      (prescribedIrreducibles N top bottom).card := by
  classical
  let S := prescribedIrreducibles N top bottom
  let T := prescribedIrreducibles N (fun j => e (top j)) (fun j => e (bottom j))
  have hmem (f : k[X]) : f ∈ S ↔ (mapEquiv e) f ∈ T := by
    dsimp only [S, T]
    rw [mem_prescribedIrreducibles, mem_prescribedIrreducibles]
    have hirr : Irreducible ((mapEquiv e) f) ↔ Irreducible f :=
      MulEquiv.irreducible_iff (f := mapEquiv e)
    rw [hirr]
    change _ ↔ (f.map e.toRingHom).Monic ∧ (f.map e.toRingHom).natDegree = N ∧
      Irreducible f ∧ MatchesCoefficients N _ _ (f.map e.toRingHom)
    simp only [monic_map_iff, natDegree_map, MatchesCoefficients,
      coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, EmbeddingLike.apply_eq_iff_eq]
  let equiv : S ≃ T := (mapEquiv e).toEquiv.subtypeEquiv hmem
  simpa only [Fintype.card_coe] using Fintype.card_congr equiv.symm

/-- The Hsu inequality is invariant under isomorphism, including its
prescribed-irreducible count and its field-size terms. -/
theorem hsuCoefficientEstimate_of_ringEquiv (e : k ≃+* K) (hsu : HsuCoefficientEstimate k) :
    HsuCoefficientEstimate K := by
  intro N l h hN hh hfit f hm hd hunit
  let g := f.map e.symm.toRingHom
  have hdeg : g.natDegree = N := by simpa only [g, natDegree_map] using hd
  have hconst : g.coeff 0 ≠ 0 := by simpa [g, coeff_map] using hunit
  have h := hsu N l h hN hh hfit g (hm.map _) hdeg hconst
  dsimp only at h ⊢
  rw [Fintype.card_congr e.toEquiv] at h
  rw [← prescribedIrreducibles_card_map e N] at h
  simpa only [g, coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] using h

/-- It suffices to prove the coefficient estimate once for each positive degree over the
prime field. The target may lie in any universe. -/
theorem hsuCoefficientEstimate_of_galoisFields (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [CharP K p]
    (h : ∀ n : ℕ, 0 < n →
      @HsuCoefficientEstimate (GaloisField p n) inferInstance (Fintype.ofFinite _)) :
    HsuCoefficientEstimate K := by
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let n := Module.finrank (ZMod p) K
  have hc : Fintype.card K = p ^ n := (FiniteField.pow_finrank_eq_card p K).symm
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hlarge : 1 < Fintype.card K := Fintype.one_lt_card
    simp [hc, hz] at hlarge
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  exact hsuCoefficientEstimate_of_ringEquiv (GaloisField.algEquivGaloisFieldOfFintype p n hc).symm.toRingEquiv (h n hn)


/-- The reciprocal-root bound on one Galois field of each positive absolute degree. -/
def CanonicalHayesRH (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 0 < d →
    @HayesReciprocalRootBound (GaloisField p d) inferInstance (Fintype.ofFinite _)

/-- The canonical reciprocal-root bounds give Hsu's estimate for every finite
field of characteristic `p`, in any universe. -/
theorem hsuCoefficientEstimate_of_canonical_hayesRH (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [Fintype k] [CharP k p] (h : CanonicalHayesRH p) :
    HsuCoefficientEstimate k := by
  apply hsuCoefficientEstimate_of_galoisFields p
  intro d hd
  let : Fintype (GaloisField p d) := Fintype.ofFinite _
  exact hsuCoefficientEstimate_of_hayesRH (h d hd)

/-- All closed points on every finite-type prime-field algebra have the
required estimates under the canonical bound. -/
theorem closedPointHsuEstimate_of_canonical_hayesRH (p : ℕ) [Fact p.Prime] (h : CanonicalHayesRH p)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    (I : Ideal A) (hI : I.IsMaximal) : ClosedPointHsuEstimate p I hI := by
  let := hI
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite (ZMod p) (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let : Finite (A ⧸ I) := Module.finite_of_finite (ZMod p)
  let : Fintype (A ⧸ I) := Fintype.ofFinite _
  let : CharP (A ⧸ I) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (A ⧸ I)).injective p
  exact hsuCoefficientEstimate_of_canonical_hayesRH p (A ⧸ I) h

end HereditaryAtomicity.PrimeCounterexample
