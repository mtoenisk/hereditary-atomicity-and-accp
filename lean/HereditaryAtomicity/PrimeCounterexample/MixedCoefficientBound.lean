import HereditaryAtomicity.PrimeCounterexample.MixedProjection
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Uniform valuative bounds before the mixed exponents are chosen

A coefficient integral over the endpoint and transverse coordinates has one
integer exponent bounding its value at every valuation of the common field.
The argument works in arbitrary ordered value groups.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedProjection

open Polynomial
open scoped Polynomial

private theorem root_value_le_of_monic {R K Γ : Type*} [CommRing R] [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (f : R →+* K) {P : R[X]}
    (hm : P.Monic) {z : K} (hz : P.eval₂ f z = 0) {B : Γ} (hB : 1 ≤ B)
    (hcoeff : ∀ j < P.natDegree, v (f (P.coeff j)) ≤ B) : v z ≤ B := by
  by_contra! h
  have h₁ : 1 < v z := hB.trans_lt h
  have hpos : 0 < v z := zero_lt_one.trans h₁
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hz
  have hs : v (∑ j ∈ Finset.range P.natDegree, f (P.coeff j) * z^j) < v z ^ P.natDegree := by
    apply v.map_sum_lt' (pow_pos hpos _)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_mul, map_pow]
    calc
      _ < v z * v z ^ j := mul_lt_mul_of_pos_right ((hcoeff j hj').trans_lt h) (pow_pos hpos _)
      _ = v z ^ (j+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h₁.le hj'
  have hneg := eq_neg_of_add_eq_zero_left hz
  rw [hneg, v.map_neg, map_pow] at hs
  exact hs.false

variable {k A K : Type*} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

/-- An integral equation furnishes a uniform bound for every valuation
already bounded on the indicated coordinate set. The bound depends only
on the element and the coordinate algebra, even if the test valuations
have arbitrary rank. -/
theorem exists_degree_of_integral_coordinates (f : A →ₐ[k] K) (G : Set A) {x : A}
    (hx : IsIntegral (Algebra.adjoin k G) x) :
    ∃ d : ℕ, ∀ (W : ValuationSubring K) (B : W.ValueGroup),
      1 ≤ B → (∀ c : k, algebraMap k K c ∈ W) →
      (∀ g ∈ G, W.valuation (f g) ≤ B) → W.valuation (f x) ≤ B ^ d := by
  classical
  let bound (z : A) (d : ℕ) := ∀ (W : ValuationSubring K) (B : W.ValueGroup),
    1 ≤ B → (∀ c : k, algebraMap k K c ∈ W) →
      (∀ g ∈ G, W.valuation (f g) ≤ B) → W.valuation (f z) ≤ B^d
  have hcoord {z : A} (hz : z ∈ Algebra.adjoin k G) : ∃ d : ℕ, bound z d := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact ⟨1,fun W B _ _ hg => (hg z hz).trans_eq (pow_one B).symm⟩
    | algebraMap r =>
      refine ⟨0,fun W B _ hk _ => ?_⟩
      rw [pow_zero,f.commutes]
      exact (W.valuation_le_one_iff _).mpr (hk r)
    | add z t _ _ hz ht =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := ht
      refine ⟨max a b,fun W B hB hk hg => ?_⟩
      rw [map_add]
      exact (W.valuation.map_add _ _).trans (max_le
        ((ha W B hB hk hg).trans (pow_le_pow_right₀ hB (le_max_left _ _)))
        ((hb W B hB hk hg).trans (pow_le_pow_right₀ hB (le_max_right _ _))))
    | mul z t _ _ hz ht =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := ht
      refine ⟨a+b,fun W B hB hk hg => ?_⟩
      rw [map_mul,map_mul,pow_add]
      exact mul_le_mul (ha W B hB hk hg) (hb W B hB hk hg) zero_le zero_le
  obtain ⟨P,hm,hz⟩ := hx
  choose degree hdegree using fun j : ℕ => hcoord (P.coeff j).property
  let d := (Finset.range P.natDegree).sup degree
  refine ⟨d,fun W B hB hk hg => ?_⟩
  let g := f.toRingHom.comp (algebraMap (Algebra.adjoin k G) A)
  have hr : P.eval₂ g (f x) = 0 := by
    change P.eval₂ (f.toRingHom.comp _) (f.toRingHom x) = 0
    rw [← hom_eval₂, hz, map_zero]
  apply root_value_le_of_monic W.valuation g hm hr (one_le_pow₀ hB)
  intro j hj
  exact (hdegree j W B hB hk hg).trans (pow_le_pow_right₀ hB (Finset.le_sup (Finset.mem_range.mpr hj)))

/-- A finite set of old generators has a common bound before any ordinary
exponent or new finite field is selected. -/
theorem exists_degree_for_finite_coefficients (f : A →ₐ[k] K) (G : Set A) (J : Finset A)
    (h : ∀ z ∈ J, IsIntegral (Algebra.adjoin k G) z) :
    ∃ d : ℕ, ∀ (W : ValuationSubring K) (B : W.ValueGroup),
      1 ≤ B → (∀ c : k, algebraMap k K c ∈ W) →
      (∀ g ∈ G, W.valuation (f g) ≤ B) → ∀ z ∈ J, W.valuation (f z) ≤ B^d := by
  classical
  choose d hd using fun z : J => exists_degree_of_integral_coordinates f G (h z z.property)
  refine ⟨Finset.univ.sup d,fun W B hB hk hg z hz => ?_⟩
  exact (hd ⟨z,hz⟩ W B hB hk hg).trans (pow_le_pow_right₀ hB
    (Finset.le_sup (f := d) (Finset.mem_univ (⟨z,hz⟩ : J))))

end HereditaryAtomicity.PrimeCounterexample.MixedProjection
