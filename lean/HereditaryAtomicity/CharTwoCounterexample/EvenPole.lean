import HereditaryAtomicity.CharP.FrobeniusCore
import Mathlib.RingTheory.Valuation.Basic

/-!
# The even pole order in the factorization cover

For the finite étale factor cover, an old uniformizer gives coordinates over the square subfield. The
odd valuation of the remainder in these coordinates gives a square approximation
inside the function field. We use additive orders, so a better approximation
has strictly larger order.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open HereditaryAtomicity.CharP
open scoped BigOperators
/-- The two coefficients of a function in the power basis of a nonsquare coordinate. -/
theorem exists_square_add_mul_square {k K : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [ExpChar k 2] [ExpChar K 2] [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = 1) {π : K} (hπ : π ∉ pthPowers K 2) (f : K) :
    ∃ a b : K, f = a ^ 2 + π * b ^ 2 := by
  obtain ⟨hg, _⟩ := finiteFunctionField_frobeniusBasis k Nat.prime_two htr hπ
  let B := frobeniusBasis Nat.prime_two π hπ hg
  obtain ⟨a, ha⟩ := (B.repr f 0).property
  obtain ⟨b, hb⟩ := (B.repr f 1).property
  refine ⟨a, b, ?_⟩
  have h := B.sum_repr f
  rw [Fin.sum_univ_two] at h
  change a ^ 2 = ((B.repr f 0 : pthPowers K 2) : K) at ha
  change b ^ 2 = ((B.repr f 1 : pthPowers K 2) : K) at hb
  rw [ha, hb]
  change f = algebraMap (pthPowers K 2) K (B.repr f 0) + π * algebraMap (pthPowers K 2) K (B.repr f 1)
  simpa [B, Algebra.smul_def, mul_comm] using h.symm

private theorem square_order_ne_odd {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : K) (z : ℤ) :
    v (x ^ 2) ≠ ((1 + 2 * z : ℤ) : WithTop ℤ) := by
  intro h
  by_cases hx : x = 0
  · rw [hx, zero_pow (by decide : 2 ≠ 0), v.map_zero] at h
    exact WithTop.coe_ne_top h.symm
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  rw [v.map_pow, ← hs, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h
  omega

/-- A nonsquare of even discrete order admits a global square approximation with an odd
remainder order strictly greater than its own. In pole-size notation this gives κ < H. -/
theorem exists_odd_order_square_remainder
    {k K : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [ExpChar k 2] [ExpChar K 2] [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = 1) (v : AddValuation K (WithTop ℤ))
    {π f : K} (hπ : v π = 1) (hf : f ∉ pthPowers K 2)
    {d : ℤ} (hd : v f = ((2 * d : ℤ) : WithTop ℤ)) :
    ∃ (a : K) (z : ℤ), v (f - a ^ 2) = ((1 + 2 * z : ℤ) : WithTop ℤ) ∧
      2 * d < 1 + 2 * z := by
  have hπns : π ∉ pthPowers K 2 := by
    rintro ⟨t, rfl⟩
    apply square_order_ne_odd v t 0
    change v (t ^ 2) = 1 at hπ
    simpa only [mul_zero, add_zero, WithTop.coe_one] using hπ
  obtain ⟨a, b, he⟩ := exists_square_add_mul_square htr hπns f
  have hb : b ≠ 0 := by
    rintro rfl
    apply hf
    rw [mem_pthPowers]
    exact ⟨a, by simpa using he.symm⟩
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hb)
  have hrem : v (π * b ^ 2) = ((1 + 2 * z : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, hπ, v.map_pow, ← hz, ← WithTop.coe_nsmul]
    norm_cast
  have hfa : f - a ^ 2 = π * b ^ 2 := by rw [he]; ring
  refine ⟨a, z, hfa ▸ hrem, ?_⟩
  by_contra! h
  have hlt : 1 + 2 * z < 2 * d := by omega
  have hvlt : v (π * b ^ 2) < v f := by simpa only [hd, hrem, WithTop.coe_lt_coe] using hlt
  have hsub := v.map_sub_eq_of_lt_right hvlt
  have he' : f - π * b ^ 2 = a ^ 2 := by rw [he]; ring
  rw [he', hrem] at hsub
  exact square_order_ne_odd v a z hsub

/-- Squaring the corrected generator uses the eliminated cover relation for B.
Here n = 2s + 1 and the correction term is f^s a. -/
theorem corrected_generator_sq {E : Type*} [CommRing E] [CharP E 2]
    {B f a : E} {L s : ℕ} (hcover : B ^ (2 * L) = f ^ (2 * s + 1) + B ^ (2 * s + 1)) :
    (B ^ L - f ^ s * a) ^ 2 = f ^ (2 * s) * (f - a ^ 2) + B ^ (2 * s + 1) := by
  rw [sub_pow_char, ← pow_mul, Nat.mul_comm L 2, hcover]
  ring

private theorem order_of_square_order {E : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) {x : E} {d : ℚ}
    (h : w (x ^ 2) = (d : WithTop ℚ)) : w x = ((d / 2 : ℚ) : WithTop ℚ) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
  rw [w.map_pow, ← hz, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h
  rw [← hz, WithTop.coe_inj]
  norm_num at h
  linarith

/-- When the first summand of the squared correction dominates, its order determines
the order of the corrected generator itself. All three input orders use old field units. -/
theorem corrected_generator_order {E : Type*} [Field E] [CharP E 2]
    (w : AddValuation E (WithTop ℚ)) {B f a : E} {L s : ℕ} {u r t : ℚ}
    (hcover : B ^ (2 * L) = f ^ (2 * s + 1) + B ^ (2 * s + 1))
    (hf : w f = ↑u) (hr : w (f - a ^ 2) = ↑r) (hB : w B = ↑t)
    (hlt : ↑(2 * s) * u + r < ↑(2 * s + 1) * t) :
    w (B ^ L - f ^ s * a) = ((((2 * s : ℕ) : ℚ) * u + r) / 2 : ℚ) := by
  have h₁ : w (f ^ (2 * s) * (f - a ^ 2)) = (↑(((2 * s : ℕ) : ℚ) * u + r) : WithTop ℚ) := by
    rw [w.map_mul, w.map_pow, hf, hr, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      nsmul_eq_mul]
  have h₂ : w (B ^ (2 * s + 1)) = (↑(((2 * s + 1 : ℕ) : ℚ) * t) : WithTop ℚ) := by
    rw [w.map_pow, hB, ← WithTop.coe_nsmul, nsmul_eq_mul]
  apply order_of_square_order w
  rw [corrected_generator_sq hcover, w.map_add_eq_of_lt_left, h₁]
  simpa only [h₁, h₂, WithTop.coe_lt_coe] using hlt

/-- For any pole and any fixed remainder order the terms of the squared correction
have distinct orders in the required direction for every sufficiently large L. -/
theorem eventually_correction_dominates {u : ℚ} (hu : u < 0) (r : ℚ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
      ((L : ℚ) + 1) * u + r < (L + 2 : ℚ) * ((L + 2 : ℚ) * u / (2 * L)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * r / (-u) + 2)
  refine ⟨max N 4, fun L hL => ?_⟩
  have h₄ : (4 : ℚ) ≤ L := by exact_mod_cast (le_max_right N 4).trans hL
  have hN' : (N : ℚ) ≤ L := by exact_mod_cast (le_max_left N 4).trans hL
  have hru : 4 * r / (-u) < (L : ℚ) - 2 := by linarith
  have hru' := (div_lt_iff₀ (neg_pos.mpr hu)).mp hru
  calc
    _ < ((L : ℚ) + 2) * (3 / 4 * u) := by linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (le_div_iff₀ (by positivity : 0 < 2 * (L : ℚ))).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (neg_nonneg.mpr hu.le)]

/-- The loss in pole size from B^L to its correction is (r-u)/2, independent of L.
This is positive for the square approximation of an even-order input. -/
theorem corrected_generator_order_loss {E : Type*} [Field E] [CharP E 2]
    (w : AddValuation E (WithTop ℚ)) {B f a : E} {L s : ℕ} {u r : ℚ}
    (hL : L ≠ 0) (hcover : B ^ (2 * L) = f ^ (2 * s + 1) + B ^ (2 * s + 1))
    (hf : w f = ↑u) (hr : w (f - a ^ 2) = ↑r)
    (hB : w B = (↑((((2 * s + 1 : ℕ) : ℚ) * u) / (2 * L)) : WithTop ℚ))
    (hlt : ↑(2 * s) * u + r < ↑(2 * s + 1) * (↑(2 * s + 1) * u / (2 * L))) :
    w (B ^ L - f ^ s * a) = w (B ^ L) + (↑((r - u) / 2) : WithTop ℚ) := by
  rw [corrected_generator_order w hcover hf hr hB hlt, w.map_pow, hB,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul]
  push_cast
  field_simp [hL]
  ring

/-- In old discrete units, the order of the correction belongs to the nonintegral
half-integer class. This detects the factor two in the ramification index. -/
theorem corrected_generator_order_ne_int {E : Type*} [Field E] [CharP E 2]
    (w : AddValuation E (WithTop ℚ)) {B f a : E} {L s : ℕ} {d z : ℤ} {t : ℚ}
    (hcover : B ^ (2 * L) = f ^ (2 * s + 1) + B ^ (2 * s + 1))
    (hf : w f = (↑(d : ℚ) : WithTop ℚ))
    (hr : w (f - a ^ 2) = (↑((1 + 2 * z : ℤ) : ℚ) : WithTop ℚ))
    (hB : w B = ↑t)
    (hlt : ↑(2 * s) * (d : ℚ) + ((1 + 2 * z : ℤ) : ℚ) < ↑(2 * s + 1) * t)
    (j : ℤ) : w (B ^ L - f ^ s * a) ≠ (↑(j : ℚ) : WithTop ℚ) := by
  rw [corrected_generator_order w hcover hf hr hB hlt]
  intro h
  have he := WithTop.coe_inj.mp h
  rw [div_eq_iff (by norm_num)] at he
  have hi : (2 * (s : ℤ)) * d + (1 + 2 * z) = j * 2 := by exact_mod_cast he
  rw [mul_assoc] at hi
  omega

/-- A corrected pair of terms has no internal cancellation. The first summand has old
integral order (or is zero) and the second has the nonintegral order of the correction,
translated by the old order of the coefficient. Apply with x = B^L and c = f^s a. -/
theorem corrected_pair_order_eq_min {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    (x : E) (a b c : K) (hb : b ≠ 0) {q : ℚ}
    (hcor : w (x - algebraMap K E c) = ↑q) (hq : ∀ j : ℤ, q ≠ (j : ℚ)) :
    w (algebraMap K E a + algebraMap K E b * x) =
      min (w (algebraMap K E (a + b * c))) (w (algebraMap K E b) + ↑q) := by
  have hsplit : algebraMap K E a + algebraMap K E b * x =
      algebraMap K E (a + b * c) + algebraMap K E b * (x - algebraMap K E c) := by
    push_cast
    ring
  obtain ⟨z, hz⟩ := hold b hb
  have hsecond : w (algebraMap K E b * (x - algebraMap K E c)) =
      (↑((z : ℚ) + q) : WithTop ℚ) := by rw [w.map_mul, hcor, hz, WithTop.coe_add]
  rw [hsplit, w.map_add_of_distinct_val, hsecond, hz, WithTop.coe_add]
  rw [hsecond]
  by_cases hzero : a + b * c = 0
  · rw [hzero, map_zero, w.map_zero]
    exact WithTop.top_ne_coe
  obtain ⟨m, hm⟩ := hold _ hzero
  rw [hm, ne_eq, WithTop.coe_inj]
  intro he
  apply hq (m - z)
  push_cast
  linarith

end HereditaryAtomicity.CharTwoCounterexample
