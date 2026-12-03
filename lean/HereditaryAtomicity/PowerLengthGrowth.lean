import HereditaryAtomicity.ExtendedNonunitLengths
import HereditaryAtomicity.ExtendedFekete
import HereditaryAtomicity.LinearPowerBounds
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real

/-!
# Extended asymptotic growth of nonunit power lengths

The slope is the supremum of actual all-nonunit power lengths divided by their
positive exponents. Values lie in the extended nonnegative reals, and finiteness
is equivalent to one uniform linear factor bound without assuming atomicity.
-/

noncomputable section
open scoped ENNReal Topology
open Filter
namespace HereditaryAtomicity

variable {R : Type*} [CommMonoid R]

/-- Extended length divided by the exponent; all asymptotic results use positive exponents. -/
def powerLengthRatio (π : R) (n : ℕ) : ℝ≥0∞ :=
  (extendedNonunitFactorizationLength (π ^ n)).toENNReal / (n : ℝ≥0∞)

/-- The supremum of all positive-power length ratios, allowing infinity. -/
def powerLengthSlope (π : R) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ (_ : 0 < n), powerLengthRatio π n

/-- Every positive-power ratio is at most the slope. -/
theorem powerLengthRatio_le_slope (π : R) (n : ℕ) (hn : 0 < n) :
    powerLengthRatio π n ≤ powerLengthSlope π :=
  le_iSup_of_le n (le_iSup_of_le hn le_rfl)

/-- The complete extended length of a positive power is bounded by exponent times slope. -/
theorem extended_power_length_le_mul_slope (π : R) {n : ℕ} (hn : 0 < n) :
    (extendedNonunitFactorizationLength (π ^ n)).toENNReal ≤
      (n : ℝ≥0∞) * powerLengthSlope π := by
  exact (ENNReal.div_le_iff' (by exact_mod_cast hn.ne') (by simp)).mp
    (powerLengthRatio_le_slope π n hn)

/-- Every actual nonunit decomposition satisfies the extended linear inequality. -/
theorem card_le_mul_powerLengthSlope (π : R) {n : ℕ} (hn : 0 < n)
    (s : Multiset R) (hnu : ∀ a ∈ s, ¬ IsUnit a)
    (hfac : Associated s.prod (π ^ n)) :
    (s.card : ℝ≥0∞) ≤ (n : ℝ≥0∞) * powerLengthSlope π := by
  have hc : (s.card : ℝ≥0∞) ≤ (extendedNonunitFactorizationLength (π ^ n)).toENNReal := by
    exact_mod_cast card_le_extendedNonunitFactorizationLength s hnu hfac
  exact hc.trans (extended_power_length_le_mul_slope π hn)

/-- A finite slope gives its literal real bound on every decomposition. -/
theorem card_le_mul_powerLengthSlope_toReal (π : R)
    (hfinite : powerLengthSlope π ≠ ∞) {n : ℕ} (hn : 0 < n)
    (s : Multiset R) (hnu : ∀ a ∈ s, ¬ IsUnit a)
    (hfac : Associated s.prod (π ^ n)) :
    (s.card : ℝ) ≤ (n : ℝ) * (powerLengthSlope π).toReal := by
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfinite)
    (card_le_mul_powerLengthSlope π hn s hnu hfac)
  simpa using hb

/-- A nonunit's powers have slope at least one, by repeated factors. -/
theorem one_le_powerLengthSlope {π : R} (hπ : ¬ IsUnit π) :
    1 ≤ powerLengthSlope π := by
  have h : (1 : ℝ≥0∞) ≤ powerLengthRatio π 1 := by
    simpa [powerLengthRatio] using
      ENat.toENNReal_mono (natCast_le_extendedNonunitFactorizationLength_pow hπ 1)
  exact h.trans (powerLengthRatio_le_slope π 1 Nat.zero_lt_one)

/-- Any one real linear bound bounds the extended slope by the same constant. -/
theorem powerLengthSlope_le_of_linear_bound (π : R) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n : ℕ, 0 < n → ∀ s : Multiset R,
      (∀ a ∈ s, ¬ IsUnit a) → Associated s.prod (π ^ n) →
      (s.card : ℝ) ≤ (n : ℝ) * C) :
    powerLengthSlope π ≤ ENNReal.ofReal C := by
  apply iSup_le
  intro n
  apply iSup_le
  intro hn
  have hf : HasLinearPowerFactorBound π := ⟨C, hC, hb⟩
  obtain ⟨L, hL⟩ := hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength.mp
    (hf.hasBoundedFactorizations hn)
  have hreal : (L : ℝ) ≤ (n : ℝ) * C :=
    HasLinearPowerFactorBound.max_length_le hb hn hL
  rw [powerLengthRatio, hL.extended_eq]
  apply (ENNReal.div_le_iff' (by exact_mod_cast hn.ne') (by simp)).mpr
  simpa only [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] using ENNReal.ofReal_le_ofReal hreal

/-- Finite slope is exactly one linear bound uniform over all positive powers. -/
theorem powerLengthSlope_ne_top_iff (π : R) :
    powerLengthSlope π ≠ ∞ ↔ HasLinearPowerFactorBound π := by
  constructor
  · intro hfinite
    refine ⟨(powerLengthSlope π).toReal + 1,
      by positivity, fun n hn s hnu hfac => ?_⟩
    calc
      (s.card : ℝ) ≤ (n : ℝ) * (powerLengthSlope π).toReal :=
        card_le_mul_powerLengthSlope_toReal π hfinite hn s hnu hfac
      _ ≤ (n : ℝ) * ((powerLengthSlope π).toReal + 1) := by gcongr; linarith
  · rintro ⟨C, hC, hb⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (powerLengthSlope_le_of_linear_bound π hC hb)

/-- The actual extended power ratios converge to their supremum, including an
infinite limit. No atomicity or preliminary boundedness assumption is used. -/
theorem powerLengthRatio_tendsto (π : R) :
    Tendsto (powerLengthRatio π) atTop (𝓝 (powerLengthSlope π)) := by
  have hs : ∀ m n : ℕ,
      (extendedNonunitFactorizationLength (π ^ m)).toENNReal +
        (extendedNonunitFactorizationLength (π ^ n)).toENNReal ≤
      (extendedNonunitFactorizationLength (π ^ (m + n))).toENNReal := by
    intro m n
    simpa only [pow_add, ENat.toENNReal_add] using
      ENat.toENNReal_mono (extendedNonunitFactorizationLength_mul_le (π ^ m) (π ^ n))
  exact ennreal_superadditive_tendsto
    (fun n => (extendedNonunitFactorizationLength (π ^ n)).toENNReal) hs

end HereditaryAtomicity
