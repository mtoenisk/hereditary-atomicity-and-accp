import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBoundary

/-! # The marked ideal size through every finite prefix

The seed has size at least ℓ/2 on its nonzero marked ideal. Balanced steps
preserve a lower bound and an ordinary step retains the fraction (M−m)/M.
The dyadic degree budget gives a uniform strict lower bound throughout the
tower, and keeps the normalized endpoint pole above 7/16.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open IdealEndpointSeed

/-- Both the normalized pole of H and the least possible size in the marked
ideal satisfy the required strict bounds at every finite prefix. -/
theorem marked_prefix_floor {ℓ : ℕ} (hℓ : 16 ≤ ℓ) (m M : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (τ : ℕ → ℝ) (h0 : τ 0 = 1/2)
    (hstep : ∀ i, τ (i+1) = τ i-(τ i*(m i : ℝ))/(M i : ℝ))
    {A V : ℕ → Type*} [∀ i, CommRing (A i)] [∀ i, CommRing (V i)]
    (J : ∀ i, Ideal (A i)) (Jpre : ∀ i, Ideal (V i)) (size : ∀ i, A i → ℝ)
    (preSize : ∀ i, V i → ℝ) (hseed : ∀ c ∈ J 0, c ≠ 0 → (ℓ : ℝ)/2 ≤ size 0 c)
    (hbalanced : ∀ i (u : ℝ), 0 ≤ u → (∀ c ∈ J i, c ≠ 0 → u ≤ size i c) →
      ∀ z ∈ Jpre i, z ≠ 0 → u ≤ preSize i z)
    (hordinary : ∀ i (u : ℝ), 0 ≤ u → (∀ c ∈ Jpre i, c ≠ 0 → u ≤ preSize i c) →
      ∀ z ∈ J (i+1), z ≠ 0 → (1-(m i : ℝ)/(M i : ℝ))*u ≤ size (i+1) z)
    (i : ℕ) :
    7/16 < τ i ∧ τ i ≤ 1/2 ∧
      (∀ z ∈ J i, z ≠ 0 → 7 < size i z) ∧ (∀ z ∈ Jpre i, z ≠ 0 → 7 < preSize i z) := by
  let e (j : ℕ) := 16 * τ j
  have he0 : e 0 = 8 := by norm_num [e,h0]
  have he (j : ℕ) : e (j+1) = e j - e j * m j / M j := by
    dsimp only [e]
    rw [hstep]
    ring
  have hτ (j : ℕ) : 7/16 < τ j ∧ τ j ≤ 1/2 := by
    obtain ⟨⟨hlo,hhi⟩,_⟩ := CurveSchedule.endpoint_budget m M e he0 hm hM he j
    dsimp only [e] at hlo hhi
    have hh : 0 < 1/(2 : ℝ)^j := by positivity
    constructor <;> linarith
  have hp (j : ℕ) : 0 ≤ (ℓ : ℝ)*τ j := mul_nonneg (Nat.cast_nonneg _)
    (by linarith [(hτ j).1])
  have hfloor (j : ℕ) : ∀ z ∈ J j, z ≠ 0 → (ℓ : ℝ)*τ j ≤ size j z := by
    induction j with
    | zero => simpa only [h0, mul_one_div] using hseed
    | succ j ih =>
      have h := hordinary j _ (hp j) (hbalanced j _ (hp j) ih)
      intro z hz hn
      convert h z hz hn using 1
      rw [hstep]
      ring
  have hfull : 7 < (ℓ : ℝ)*τ i := by
    have hl : (16 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith [(hτ i).1, mul_le_mul_of_nonneg_right hl (by linarith [(hτ i).1] : 0 ≤ τ i)]
  exact ⟨(hτ i).1, (hτ i).2, fun z hz hn => hfull.trans_le (hfloor i z hz hn),
    fun z hz hn => hfull.trans_le (hbalanced i _ (hp i) (hfloor i) z hz hn)⟩

/-- The initial lower-bound input holds on the explicit torsion seed in the
pole normalization used by the marked construction. -/
theorem marked_seed_floor {σ k : Type*} [Field k] {ℓ b : ℕ} (hℓ : 0 < ℓ) (hb : ℓ ≤ b)
    {c : Coordinates σ k ℓ b} (hc : c ∈ markedIdeal (Parameters σ k) ℓ b) (hc0 : c ≠ 0) :
    (ℓ : ℝ)/2 ≤ (poleOrder hℓ c : ℝ)/2 := by
  have h : (ℓ : ℝ) ≤ poleOrder hℓ c := by exact_mod_cast markedIdeal_min_order hℓ hb hc hc0
  linarith

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
