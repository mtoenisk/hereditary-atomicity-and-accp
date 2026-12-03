import HereditaryAtomicity.ConductorPowerBounds
import HereditaryAtomicity.PowerLengthGrowth
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Conductor-return decompositions for asymptotic factorization growth

The quotients used here are literal fractions in the source ring. Their
nonunit decompositions count all nonunits, without atomicity or hereditary
atomicity and without a residue-field hypothesis.
-/

noncomputable section
open scoped NNReal
namespace HereditaryAtomicity

/-- The exponent sufficient to return the kth power of a source product through
an actual power conductor. -/
def conductorPowerIndex (h k : ℕ) (u : ℝ) : ℕ := ⌈(k : ℝ) * u⌉₊ + h

section Local
variable {K : Type*} [Field K]
    (R : Subring K) [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

/-- An upper bound u for a nonzero product profile gives an actual returned
quotient, and k copies of every original nonunit plus one more nonunit. -/
theorem conductor_power_source_decomposition
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (s : Multiset R) (hs0 : s.prod ≠ 0) (hsnu : ∀ a ∈ s, ¬ IsUnit a)
    (u : ℝ) (hu : ∀ P,
      localNormalizationProfile R K hfield hB π hπ0 hπnu (s.prod : K) P ≤ u)
    (k : ℕ) :
    ∃ y : R, y ≠ 0 ∧ ¬ IsUnit y ∧
      (y : K) = (π : K) ^ conductorPowerIndex h k u / (s.prod : K)^k ∧
      (y ::ₘ (k • s)).prod = π ^ conductorPowerIndex h k u ∧
      (y ::ₘ (k • s)).card = k * s.card + 1 ∧
      ∀ a ∈ y ::ₘ (k • s), ¬ IsUnit a := by
  have hπK : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ0
  have hsK : (s.prod : K) ≠ 0 := Subtype.coe_ne_coe.mpr hs0
  let n := conductorPowerIndex h k u
  let q : K := (π : K)^n / (s.prod : K)^k
  have hq0 : q ≠ 0 := div_ne_zero (pow_ne_zero n hπK) (pow_ne_zero k hsK)
  have hqP (P) : (h : ℝ) ≤ localNormalizationProfile R K hfield hB π hπ0 hπnu q P := by
    change (h : ℝ) ≤ realValuationOrder
      (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
      ((π : K)^n / (s.prod : K)^k)
    rw [realValuationOrder_div _ (pow_ne_zero n hπK) (pow_ne_zero k hsK),
      realValuationOrder_pow, realValuationOrder_pow]
    change (h : ℝ) ≤ (n : ℝ) *
      localNormalizationProfile R K hfield hB π hπ0 hπnu (π : K) P -
      (k : ℝ) * localNormalizationProfile R K hfield hB π hπ0 hπnu (s.prod : K) P
    rw [localNormalizationProfile_self R hfield hB π hπ0 hπnu, mul_one]
    have hk := mul_le_mul_of_nonneg_left (hu P) (Nat.cast_nonneg k)
    have hc := Nat.le_ceil ((k : ℝ) * u)
    dsimp [n, conductorPowerIndex]
    rw [Nat.cast_add]
    linarith
  have hqR : q ∈ R := localNormalization_closed_conductor_mem R hfield hB π hπ0 hπnu
    hcond hq0 hqP
  let y : R := ⟨q, hqR⟩
  have hy0 : y ≠ 0 := fun hy => hq0 (congrArg Subtype.val hy)
  obtain ⟨P, _, _⟩ := localNormalizationProfile_exists_extrema R K hfield hB π hπ0 hπnu hsK
  have hynu : ¬ IsUnit y := not_isUnit_of_localNormalizationProfile_pos
    R hfield hB π hπ0 hπnu y P ((by exact_mod_cast hh : (0 : ℝ) < h).trans_le (hqP P))
  have hrep_aux : ∀ j : ℕ, ∀ a ∈ j • s, ¬ IsUnit a := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      intro a ha
      rw [succ_nsmul] at ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact ih a ha
      · exact hsnu a ha
  refine ⟨y, hy0, hynu, rfl, ?_, ?_, ?_⟩
  · apply Subtype.val_injective
    simp only [Multiset.prod_cons, Multiset.prod_nsmul, Subring.coe_mul, Subring.coe_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero k hsK)
  · simp [Multiset.card_nsmul]
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hynu
    · exact hrep_aux k a ha

/-- The returned quotient gives the indicated actual nonunit length. -/
theorem conductor_power_length_mem
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (s : Multiset R) (hs0 : s.prod ≠ 0) (hsnu : ∀ a ∈ s, ¬ IsUnit a)
    (u : ℝ) (hu : ∀ P,
      localNormalizationProfile R K hfield hB π hπ0 hπnu (s.prod : K) P ≤ u)
    (k : ℕ) :
    k * s.card + 1 ∈ nonunitFactorizationLengths (π ^ conductorPowerIndex h k u) := by
  obtain ⟨y, _, _, _, hp, hc, hn⟩ :=
    conductor_power_source_decomposition R hfield hB π hπ0 hπnu hh hcond s hs0 hsnu u hu k
  exact ⟨y ::ₘ (k • s), hn, hp ▸ Associated.refl _, hc⟩

/-- A real uniform linear bound on all powers bounds every finite product's
factor count by C times any upper bound for its profile. -/
theorem conductor_product_card_le_of_linear_bound
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ), 0 < n → ∀ factors : Multiset R,
      (∀ a ∈ factors, ¬ IsUnit a) → Associated factors.prod (π^n) →
      (factors.card : ℝ) ≤ (n : ℝ) * C)
    (s : Multiset R) (hs0 : s.prod ≠ 0) (hsnu : ∀ a ∈ s, ¬ IsUnit a)
    (u : ℝ) (hu0 : 0 ≤ u) (hu : ∀ P,
      localNormalizationProfile R K hfield hB π hπ0 hπnu (s.prod : K) P ≤ u) :
    (s.card : ℝ) ≤ u * C := by
  by_contra! hcontra
  have hgap : 0 < (s.card : ℝ) - u * C := sub_pos.mpr hcontra
  obtain ⟨k, hk⟩ := exists_nat_gt (((1 : ℝ) + h) * C / ((s.card : ℝ) - u * C))
  obtain ⟨y, _, _, _, hp, hc, hn⟩ :=
    conductor_power_source_decomposition R hfield hB π hπ0 hπnu hh hcond s hs0 hsnu u hu k
  have hnpos : 0 < conductorPowerIndex h k u := by
    exact lt_of_lt_of_le hh (Nat.le_add_left _ _)
  have hb := hbound (conductorPowerIndex h k u) hnpos (y ::ₘ (k • s)) hn
    (hp ▸ Associated.refl _)
  rw [hc] at hb
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) hu0)).le
  have hnle : (conductorPowerIndex h k u : ℝ) ≤ (k : ℝ) * u + 1 + h := by
    dsimp [conductorPowerIndex]
    push_cast
    linarith
  have hub := mul_le_mul_of_nonneg_right hnle hC
  have hk' := (div_lt_iff₀ hgap).mp hk
  push_cast at hb
  nlinarith

/-- Every finite source product gives a lower bound on the extended slope.
The infinite-slope case is included and requires no real-valued convention. -/
theorem conductor_product_ratio_le_powerLengthSlope
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (s : Multiset R) (hs0 : s.prod ≠ 0) (hsnu : ∀ a ∈ s, ¬ IsUnit a)
    (u : ℝ) (hu0 : 0 < u) (hu : ∀ P,
      localNormalizationProfile R K hfield hB π hπ0 hπnu (s.prod : K) P ≤ u) :
    ENNReal.ofReal ((s.card : ℝ) / u) ≤ powerLengthSlope π := by
  by_cases hfinite : powerLengthSlope π = ⊤
  · simp [hfinite]
  apply ENNReal.ofReal_le_of_le_toReal
  apply (div_le_iff₀ hu0).mpr
  have hc := conductor_product_card_le_of_linear_bound R hfield hB π hπ0 hπnu
    hh hcond (powerLengthSlope π).toReal ENNReal.toReal_nonneg
    (fun _ hn s hnu hfac => card_le_mul_powerLengthSlope_toReal π hfinite hn s hnu hfac)
    s hs0 hsnu u hu0.le hu
  simpa only [mul_comm] using hc

end Local
end HereditaryAtomicity
