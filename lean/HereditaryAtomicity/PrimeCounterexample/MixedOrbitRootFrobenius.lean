import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

/-! # Frobenius transport of conjugate factors

Over a finite base field of order q, raising a root to its qth power composes
its coefficient label with the relative Frobenius of the label field. Numbering
the embeddings by powers of this automorphism converts that action to rotation.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootFrobenius

open Polynomial
open scoped Polynomial

noncomputable section

/-- Evaluation commutes with transport when the coefficient square commutes. -/
theorem aeval_conjugate_of_commutes {L E : Type*} [CommRing L] [CommRing E] [Algebra L E]
    (Q : L[X]) (f g : L →+* L) (F : E →+* E)
    (h : ∀ a, algebraMap L E (g a) = F (algebraMap L E (f a))) (x : E) :
    aeval (F x) (Q.map g) = F (aeval x (Q.map f)) := by
  simp only [aeval_def, eval₂_map, hom_eval₂]
  exact congrArg (fun b : L →+* E => Q.eval₂ b (F x)) (RingHom.ext h)

/-- A common overfield containing the label field and all roots of the
descended specialization. It is finite when the label field is finite. -/
abbrev OrbitSplittingField {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    (P : K[X]) := (P.map (algebraMap K L)).SplittingField

theorem splits_orbitSplittingField {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    (P : K[X]) : (P.map (algebraMap K (OrbitSplittingField L P))).Splits := by
  rw [IsScalarTower.algebraMap_eq K L (OrbitSplittingField L P), ← map_map]
  exact SplittingField.splits _

section Roots

variable {K L E : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]

/-- Evaluation at the qth power equals the qth power of the evaluation at
the previous label. This holds throughout the coefficient algebra. -/
theorem aeval_conjugate_qpow [CommRing E] [Algebra K E] [Algebra L E]
    (Q : L[X]) (σ : L ≃ₐ[K] L) (x : E) :
    aeval (x ^ Nat.card K) (Q.map (σ.trans (FiniteField.frobeniusAlgEquivOfAlgebraic K L)).toRingHom) =
      (aeval x (Q.map σ.toRingHom)) ^ Nat.card K := by
  rw [← Fintype.card_eq_nat_card]
  exact aeval_conjugate_of_commutes Q _ _ (FiniteField.frobeniusAlgHom K E).toRingHom
    (fun a => map_pow (algebraMap L E) (σ a) (Fintype.card K)) x

/-- The q-power of a root belongs to the next conjugate factor. -/
theorem root_conjugate_qpow [Field E] [Algebra K E] [Algebra L E]
    (Q : L[X]) (σ : L ≃ₐ[K] L) {x : E} (hx : x ∈ (Q.map σ.toRingHom).rootSet E) :
    x ^ Nat.card K ∈ (Q.map (σ.trans (FiniteField.frobeniusAlgEquivOfAlgebraic K L)).toRingHom).rootSet E := by
  obtain ⟨hn, hz⟩ := mem_rootSet.mp hx
  refine mem_rootSet.mpr ⟨?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (σ.trans _).injective).mpr
      ((Polynomial.map_ne_zero_iff σ.injective).mp hn)
  · rw [aeval_conjugate_qpow, hz, zero_pow (Nat.card_pos (α := K)).ne']

end Roots

section Numbering

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- The label numbered j is the jth power of the relative Frobenius. -/
def frobeniusLabels : Fin (Module.finrank K L) ≃ (L ≃ₐ[K] L) :=
  Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L)

/-- Numbering by powers of Frobenius with the residue degree written r+1. -/
def frobeniusLabelsOfRank {r : ℕ} (h : Module.finrank K L = r + 1) :
    Fin (r+1) ≃ (L ≃ₐ[K] L) :=
  (finCongr h.symm).trans (frobeniusLabels K L)

/-- Frobenius on constant-field embeddings is one step of the residue rotation. -/
theorem frobeniusLabelsOfRank_succ {r : ℕ} (h : Module.finrank K L = r + 1) (i : Fin (r+1)) :
    frobeniusLabelsOfRank K L h (i+1) =
      (frobeniusLabelsOfRank K L h i).trans (FiniteField.frobeniusAlgEquivOfAlgebraic K L) := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  change F ^ (i+1).val = F * F ^ i.val
  have ho : orderOf F = r+1 := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).trans h
  have hm : (i+1).val = (i.val+1) % (r+1) := by
    rw [Fin.val_add]
    change (i.val + 1 % (r+1)) % (r+1) = _
    exact Nat.add_mod_mod _ _ _
  have reduce (n : ℕ) : F ^ (n % (r+1)) = F ^ n := by rw [← ho, pow_mod_orderOf]
  rw [hm, reduce, pow_succ']

/-- Numbering the residue fibres by powers of Frobenius sends its action to
addition of one on the finite index set. -/
theorem numberedLabel_succ {X : Type*} {r : ℕ} (h : Module.finrank K L = r+1)
    (μ : X → (L ≃ₐ[K] L)) (F : X → X)
    (hcov : ∀ x, μ (F x) = (μ x).trans (FiniteField.frobeniusAlgEquivOfAlgebraic K L))
    (x : X) :
    (frobeniusLabelsOfRank K L h).symm (μ (F x)) =
      (frobeniusLabelsOfRank K L h).symm (μ x) + 1 := by
  apply (frobeniusLabelsOfRank K L h).injective
  rw [Equiv.apply_symm_apply, frobeniusLabelsOfRank_succ, Equiv.apply_symm_apply, hcov]

end Numbering

/-- Reindex a labelled frame along a bijection with the residue labels. -/
def numberedFrame {I S A X : Type*} {μ : X → S} (e : I ≃ S)
    (u : MixedChebotarevTwists.Frame (@Prod.fst S A) μ) :
    MixedChebotarevTwists.Frame (@Prod.fst I A) (e.symm ∘ μ) :=
  ⟨(e.prodCongr (Equiv.refl A)).trans u.val, fun x => by
    change e.symm (μ (u.val (e x.1, x.2))) = _
    rw [u.property]
    exact e.symm_apply_apply _⟩

end

end HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootFrobenius
