import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import Mathlib.Tactic.ComputeDegree

/-! # Protected two-colour point data from the ordinary equations -/

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

open Polynomial
open scoped Polynomial

/-- The tagged polynomial over the old stage before evaluating either
geometric point, with the generator slots indexed by their exponents. -/
noncomputable def oldTagged {A : Type*} [CommRing A] (slots : Finset ℕ) (a : ℕ → A)
    (G : A[X]) : A[X] := X^5 + X^6 + (∑ j ∈ slots, C (a j) * X^j) + G

theorem taggedTail_eq_oldTagged {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (slots : Finset ℕ) (a : ℕ → A) (c₀ c₁ c₂ c₃ : k) :
    MixedOrdinary.taggedTail (fun j : slots => a j) (fun j : slots => (j : ℕ)) c₀ c₁ c₂ c₃ =
      oldTagged slots a ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map (algebraMap k A)) := by
  unfold MixedOrdinary.taggedTail oldTagged
  rw [slots.sum_coe_sort (fun j => C (a j) * X^j)]

variable {D Ω : Type*} [CommRing D] [Field Ω]

/-- Evaluating the product and ordinary cover equations gives the tagged
ratio equation, whether the old endpoint or the ratio vanishes or not. -/
theorem point_ratio_equation {A : Subring D} (f : D →+* Ω) (K : Subfield Ω) (φ : A →ₐ[ℤ] K)
    (eval : ∀ x : A, (φ x : Ω) = f x) (slots : Finset ℕ) (a : ℕ → A) (G : A[X])
    (e w : A) (x t : D) (m n : ℕ) (hxy : x*t = e)
    (hrel : x^m+t^n+(oldTagged slots a G).eval₂ A.subtype t = w) :
    f t ^ (m+n) + aeval (f t) (MixedSeparation.ratioTail m slots (φ ∘ a)
      (G.map φ.toRingHom - C (φ w)) (φ e ^ m)) = 0 := by
  have hj : (algebraMap K Ω).comp φ.toRingHom = f.comp A.subtype := RingHom.ext eval
  have hm : (oldTagged slots a G).map φ.toRingHom =
      oldTagged slots (φ ∘ a) (G.map φ.toRingHom) := by
    simp [oldTagged, Polynomial.map_sum]
  have h₁ : f x * f t = algebraMap K Ω (φ e) := by
    rw [← map_mul,hxy]
    exact (RingHom.congr_fun hj e).symm
  have h₂ : f x ^ m + f t ^ n + (oldTagged slots (φ ∘ a) (G.map φ.toRingHom)).aeval (f t) =
      algebraMap K Ω (φ w) := by
    rw [← hm, aeval_def, eval₂_map, hj, ← hom_eval₂, ← map_pow, ← map_pow, ← map_add, ← map_add]
    exact hrel ▸ (eval w).symm
  have heq : oldTagged slots (φ ∘ a) (G.map φ.toRingHom) - C (φ w) =
      MixedSeparation.taggedPart slots (φ ∘ a) (G.map φ.toRingHom - C (φ w)) := by
    unfold oldTagged MixedSeparation.taggedPart
    abel
  have h := OrdinaryPresentation.aeval_ratioEliminant (φ e) (φ w)
    (oldTagged slots (φ ∘ a) (G.map φ.toRingHom)) h₁ h₂
  rw [OrdinaryPresentation.ratioEliminant, heq] at h
  simpa only [MixedSeparation.ratioTail, map_add, map_pow, aeval_X, add_assoc] using h

/-- Construct both point equations from the actual cover equations over the
old stage. The only residue-degree input is the protected lower bound
in the shared field when the first ratio value is nonzero. -/
noncomputable def ProtectedPair.of_ordinary
    {k : Type*} [Field k] [Algebra k D] (A : Subring D) (f g : D →+* Ω)
    (K : Subfield Ω) (φ ψ : A →ₐ[ℤ] K)
    (eval₁ : ∀ a : A, (φ a : Ω) = f a) (eval₂ : ∀ a : A, (ψ a : Ω) = g a)
    (const₁ : ∀ c : k, f (algebraMap k D c) ∈ K)
    (const₂ : ∀ c : k, g (algebraMap k D c) ∈ K)
    (i m n H : ℕ) (slots : Finset ℕ) (a : ℕ → A)
    (hgen : Algebra.adjoin ℤ (a '' (slots : Set ℕ)) = ⊤)
    (hH : 6 ≤ H) (hslot : ∀ j ∈ slots, 6 < j ∧ j ≤ H)
    (G : A[X]) (hG : G.natDegree ≤ 3) (e w : A) (x t : D) (hxy : x*t = e)
    (hrel : x^m+t^n+(oldTagged slots a G).eval₂ A.subtype t = w)
    (hdeg : f t ≠ 0 → i*(m+H) < (minpoly K (f t)).natDegree) : ProtectedPair (k := k) A f g i t where
  K := K
  φ := φ
  ψ := ψ
  eval₁ := eval₁
  eval₂ := eval₂
  constants₁ := const₁
  constants₂ := const₂
  slots := slots
  generators := a
  generate := hgen
  m := m
  M := m+n
  H := H
  markerBound := hH
  slotBound := hslot
  low₁ := G.map φ.toRingHom - C (φ w)
  low₂ := G.map ψ.toRingHom - C (ψ w)
  lowDegree₁ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hG
  lowDegree₂ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hG
  c₁ := φ e ^ m
  c₂ := ψ e ^ m
  degree := hdeg
  equation₁ := point_ratio_equation f K φ eval₁ slots a G e w x t m n hxy hrel
  equation₂ := point_ratio_equation g K ψ eval₂ slots a G e w x t m n hxy hrel

/-- The restriction of one point to the final constants, viewed in the
shared comparison field. The second point has its own restriction. -/
def constantsMap {k : Type*} [Field k] [Algebra k D] (f : D →+* Ω)
    (K : Subfield Ω) (hf : ∀ c : k, f (algebraMap k D c) ∈ K) : k →+* K :=
  (f.comp (algebraMap k D)).codRestrict K.toSubring hf

private theorem equation_of_new_constants
    {k : Type*} [Field k] [Algebra k D] {A : Subring D} (f : D →+* Ω) (K : Subfield Ω)
    (φ : A →ₐ[ℤ] K) (hev : ∀ a : A, (φ a : Ω) = f a) (hf : ∀ c : k, f (algebraMap k D c) ∈ K)
    (slots : Finset ℕ) (a : ℕ → A) (G : k[X]) (e w : A) (x t : D) (m n : ℕ)
    (hxy : x*t = e) (hr : x^m+t^n+(oldTagged slots (fun j => (a j : D))
      (G.map (algebraMap k D))).eval t = w) :
    f t ^ (m+n) + aeval (f t) (MixedSeparation.ratioTail m slots (φ ∘ a)
      (G.map (constantsMap f K hf) - C (φ w)) (φ e ^ m)) = 0 := by
  let B := G.map (constantsMap f K hf)
  have hemap : (algebraMap K Ω).comp (constantsMap f K hf) = f.comp (algebraMap k D) := rfl
  have hcoef (j : ℕ) : algebraMap K Ω (φ (a j)) = f (a j) := hev _
  have hm : (oldTagged slots (φ ∘ a) B).map (algebraMap K Ω) =
      (oldTagged slots (fun j => (a j : D)) (G.map (algebraMap k D))).map f := by
    simp [oldTagged, B, Polynomial.map_sum, Polynomial.map_map, hemap, hcoef]
  have h₁ : f x * f t = algebraMap K Ω (φ e) := by
    rw [← map_mul,hxy]
    exact (hev e).symm
  have h₂ : f x ^ m + f t ^ n + (oldTagged slots (φ ∘ a) B).aeval (f t) = algebraMap K Ω (φ w) := by
    rw [aeval_def, eval₂_eq_eval_map, hm, eval_map_apply, ← map_pow, ← map_pow, ← map_add, ← map_add, hr]
    exact (hev w).symm
  have heq : oldTagged slots (φ ∘ a) B - C (φ w) =
      MixedSeparation.taggedPart slots (φ ∘ a) (B - C (φ w)) := by
    unfold oldTagged MixedSeparation.taggedPart
    abel
  have h := OrdinaryPresentation.aeval_ratioEliminant (φ e) (φ w)
    (oldTagged slots (φ ∘ a) B) h₁ h₂
  rw [OrdinaryPresentation.ratioEliminant, heq] at h
  simpa only [MixedSeparation.ratioTail, map_add, map_pow, aeval_X, add_assoc] using h

/-- The cubic may be chosen in a new constant field. Only the old stage
is generated by the encoding slots. Both geometric points evaluate the
new cubic through their own embeddings of the final constants. -/
noncomputable def ProtectedPair.of_ordinary_cubic
    {k : Type*} [Field k] [Algebra k D] (A : Subring D) (f g : D →+* Ω)
    (K : Subfield Ω) (φ ψ : A →ₐ[ℤ] K)
    (eval₁ : ∀ a : A, (φ a : Ω) = f a) (eval₂ : ∀ a : A, (ψ a : Ω) = g a)
    (const₁ : ∀ c : k, f (algebraMap k D c) ∈ K)
    (const₂ : ∀ c : k, g (algebraMap k D c) ∈ K)
    (i m n H : ℕ) (slots : Finset ℕ) (a : ℕ → A)
    (hgen : Algebra.adjoin ℤ (a '' (slots : Set ℕ)) = ⊤)
    (hH : 6 ≤ H) (hslot : ∀ j ∈ slots, 6 < j ∧ j ≤ H)
    (c₀ c₁ c₂ c₃ : k) (e w : A) (x t : D) (hxy : x*t = e)
    (hr : x^m+t^n+(oldTagged slots (fun j => (a j : D))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map (algebraMap k D))).eval t = w)
    (hdeg : f t ≠ 0 → i*(m+H) < (minpoly K (f t)).natDegree) : ProtectedPair (k := k) A f g i t := by
  let G := MixedOrdinary.cubic c₀ c₁ c₂ c₃
  have hG : G.natDegree ≤ 3 := by unfold G MixedOrdinary.cubic; compute_degree
  exact {
    K := K, φ := φ, ψ := ψ, eval₁ := eval₁, eval₂ := eval₂, constants₁ := const₁, constants₂ := const₂
    slots := slots, generators := a, generate := hgen, m := m, M := m+n, H := H
    markerBound := hH, slotBound := hslot
    low₁ := G.map (constantsMap f K const₁) - C (φ w)
    low₂ := G.map (constantsMap g K const₂) - C (ψ w)
    lowDegree₁ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hG
    lowDegree₂ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hG
    c₁ := φ e ^ m, c₂ := ψ e ^ m, degree := hdeg
    equation₁ := equation_of_new_constants f K φ eval₁ const₁ slots a G e w x t m n hxy hr
    equation₂ := equation_of_new_constants g K ψ eval₂ const₂ slots a G e w x t m n hxy hr }

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
