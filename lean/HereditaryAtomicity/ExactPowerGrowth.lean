import HereditaryAtomicity.NormalizationMeasureDuality
import HereditaryAtomicity.PowerLengthGrowth
import HereditaryAtomicity.ConductorPowerBounds
import HereditaryAtomicity.ConductorAverageGrowth

/-!
# Exact probability gaps and growth of actual source power lengths

All decompositions use intrinsic nonunits of the source. The additive degree
is the integral of the actual normalized branch profile against an actual
regular Borel probability measure. Its factor-count bound uses no atomicity.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Topology
open Filter
namespace HereditaryAtomicity

variable {K : Type*} [Field K] (R : Subring K)
    [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

local instance : MeasurableSpace (MaximalSpectrum (integralClosure R K)) := borel _
local instance : BorelSpace (MaximalSpectrum (integralClosure R K)) := ⟨rfl⟩

/-- The actual integral degree on the source ring. Additivity below excludes zero. -/
def localNormalizationMeasureDegree (μ : LocalNormalizationProbabilityMeasure R K)
    (a : R) : ℝ :=
  ∫ P, localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P ∂μ.toMeasure

/-- Intrinsic source units have integral degree zero. -/
theorem localNormalizationMeasureDegree_unit (μ : LocalNormalizationProbabilityMeasure R K)
    (a : R) (ha : IsUnit a) :
    localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ a = 0 := by
  have hp (P : MaximalSpectrum (integralClosure R K)) :
      localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P = 0 := by
    have hv := coefficient_unit_value R.subtype
      (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
      (localNormalizationValuations_le_one R K hfield hB π hπ0 hπnu P) ha
    change (localNormalizationValuations R K hfield hB π hπ0 hπnu P) (a : K) = 1 at hv
    simp only [localNormalizationProfile, realValuationOrder, hv,
      NNReal.coe_one, Real.log_one, neg_zero]
  simp only [localNormalizationMeasureDegree, hp, integral_zero]

/-- Profile integrability licenses additivity of the actual integral degree. -/
theorem localNormalizationMeasureDegree_mul (μ : LocalNormalizationProbabilityMeasure R K)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ (a * b) =
      localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ a +
      localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ b := by
  have hp (P : MaximalSpectrum (integralClosure R K)) :
      localNormalizationProfile R K hfield hB π hπ0 hπnu ((a * b : R) : K) P =
        localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P +
        localNormalizationProfile R K hfield hB π hπ0 hπnu (b : K) P :=
    realValuationOrder_mul _ (Subtype.coe_ne_coe.mpr ha) (Subtype.coe_ne_coe.mpr hb)
  simp only [localNormalizationMeasureDegree, hp]
  exact integral_add
    (localNormalizationProfile_integrable R K hfield hB π hπ0 hπnu μ (Subtype.coe_ne_coe.mpr ha))
    (localNormalizationProfile_integrable R K hfield hB π hπ0 hπnu μ (Subtype.coe_ne_coe.mpr hb))

/-- The degree is nonnegative on every nonzero source element. -/
theorem localNormalizationMeasureDegree_nonneg (μ : LocalNormalizationProbabilityMeasure R K)
    (a : R) (ha : a ≠ 0) :
    0 ≤ localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ a :=
  integral_nonneg (localNormalizationProfile_nonneg R K hfield hB π hπ0 hπnu a ha)

/-- Every source nonunit has degree at least the same actual measure gap. -/
theorem localNormalizationMeasureGap_le_degree (μ : LocalNormalizationProbabilityMeasure R K)
    (a : R) (ha : a ≠ 0) (hanu : ¬ IsUnit a) :
    localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ ≤
      localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ a :=
  profileMeasureGap_le_integral
    (localNormalizationSourceProfiles R K hfield hB π hπ0 hπnu)
    (fun x P => localNormalizationProfile_nonneg R K hfield hB π hπ0 hπnu
      x.val x.property.1 P) μ ⟨a, ha, hanu⟩

/-- Probability mass one makes the degree of the nth anchor power exactly n. -/
@[simp] theorem localNormalizationMeasureDegree_anchor_pow
    (μ : LocalNormalizationProbabilityMeasure R K) (n : ℕ) :
    localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ (π ^ n) = (n : ℝ) := by
  simp only [localNormalizationMeasureDegree, Subring.coe_pow,
    localNormalizationProfile_anchor_pow]
  simp [integral_const, measureReal_def]

/-- Every actual source nonunit decomposition obeys the probability-gap bound. -/
theorem power_factor_card_mul_measureGap_le
    (μ : LocalNormalizationProbabilityMeasure R K) (n : ℕ)
    (s : Multiset R) (hsnu : ∀ a ∈ s, ¬ IsUnit a)
    (hfac : Associated s.prod (π ^ n)) :
    (s.card : ℝ) * localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ ≤ (n : ℝ) := by
  have hb := Factorization.factorization_card_mul_le_realDegree
    (localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ)
    (localNormalizationMeasureDegree_unit R hfield hB π hπ0 hπnu μ)
    (localNormalizationMeasureDegree_mul R hfield hB π hπ0 hπnu μ)
    (pow_ne_zero n hπ0)
    (localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ)
    (fun a ha _ => localNormalizationMeasureDegree_nonneg R hfield hB π hπ0 hπnu μ a ha)
    (fun a ha _ hanu => localNormalizationMeasureGap_le_degree R hfield hB π hπ0 hπnu μ a ha hanu)
    s hsnu hfac
  simpa only [localNormalizationMeasureDegree_anchor_pow] using hb

/-- A positive probability gap bounds the complete extended power slope. -/
theorem powerLengthSlope_le_inv_measureGap
    (μ : LocalNormalizationProbabilityMeasure R K)
    (hgap : 0 < localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ) :
    powerLengthSlope π ≤
      (ENNReal.ofReal (localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ))⁻¹ := by
  have hb := powerLengthSlope_le_of_linear_bound π (inv_pos.mpr hgap)
    (fun n _ s hs hfac => (le_div_iff₀ hgap).mpr
      (power_factor_card_mul_measureGap_le R hfield hB π hπ0 hπnu μ n s hs hfac))
  simpa only [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hgap] using hb

/-- The optimal probability gap bounds the slope even when it is zero.
This direction does not require a conductor. -/
theorem powerLengthSlope_le_inv_measureBeta :
    powerLengthSlope π ≤
      (ENNReal.ofReal (localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu))⁻¹ := by
  by_cases hpos : 0 < localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu
  · obtain ⟨μ, hμ⟩ := localNormalizationMeasureBeta_regular_optimizer R hfield hB π hπ0 hπnu
    have hmupos : 0 < localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ := hμ ▸ hpos
    simpa only [hμ] using powerLengthSlope_le_inv_measureGap R hfield hB π hπ0 hπnu μ hmupos
  · have hz : localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu = 0 :=
      le_antisymm (le_of_not_gt hpos)
        (localNormalizationMeasureBeta_nonneg R hfield hB π hπ0 hπnu)
    simp only [hz, ENNReal.ofReal_zero, ENNReal.inv_zero, le_top]

/-- The conductor comparison gives the exact extended slope, including zero
probability gap and infinite growth. -/
theorem powerLengthSlope_eq_inv_measureBeta
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    powerLengthSlope π =
      (ENNReal.ofReal (localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu))⁻¹ := by
  apply le_antisymm (powerLengthSlope_le_inv_measureBeta R hfield hB π hπ0 hπnu)
  rw [localNormalizationMeasureBeta_eq_averageTau]
  exact conductor_profileAverageTau_inv_le_powerLengthSlope R hfield hB π hπ0 hπnu hh hcond

/-- The reciprocal identity uses extended nonnegative values, so the
zero-gap/infinite-growth case is a literal equality rather than a convention. -/
theorem localNormalizationMeasureBeta_eq_inv_powerLengthSlope
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    ENNReal.ofReal (localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu) =
      (powerLengthSlope π)⁻¹ := by
  rw [powerLengthSlope_eq_inv_measureBeta R hfield hB π hπ0 hπnu hh hcond, inv_inv]

/-- A positive optimal probability gap is exactly one finite linear bound
uniform over all positive powers and all their intrinsic nonunit decompositions. -/
theorem measureBeta_pos_iff_linearPowerFactorBound
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    0 < localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ↔
      HasLinearPowerFactorBound π := by
  rw [← powerLengthSlope_ne_top_iff,
    powerLengthSlope_eq_inv_measureBeta R hfield hB π hπ0 hπnu hh hcond,
    ENNReal.inv_ne_top, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Vanishing gap means genuinely infinite asymptotic power growth. -/
theorem measureBeta_eq_zero_iff_powerLengthSlope_eq_top
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu = 0 ↔
      powerLengthSlope π = ⊤ := by
  rw [powerLengthSlope_eq_inv_measureBeta R hfield hB π hπ0 hπnu hh hcond,
    ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]
  exact ⟨fun hz => hz.le, fun hz => le_antisymm hz
    (localNormalizationMeasureBeta_nonneg R hfield hB π hπ0 hπnu)⟩

/-- The exact numerical conclusion of the scalar-length criterion on actual normalization branches.
The measure maximum and extended limit both exist. There is no residue-field,
arithmetic-base, atomicity or hereditary-atomicity premise. -/
theorem exact_power_growth
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    0 ≤ localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ∧
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ≤ 1 ∧
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu =
      localNormalizationAverageTau R hfield hB π hπ0 hπnu ∧
    ENNReal.ofReal (localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu) =
      (powerLengthSlope π)⁻¹ ∧
    1 ≤ powerLengthSlope π ∧
    Tendsto (powerLengthRatio π) atTop (𝓝 (powerLengthSlope π)) ∧
    ∃ μ : LocalNormalizationProbabilityMeasure R K,
      localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ =
        localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu :=
  ⟨localNormalizationMeasureBeta_nonneg R hfield hB π hπ0 hπnu,
    localNormalizationMeasureBeta_le_one R hfield hB π hπ0 hπnu,
    localNormalizationMeasureBeta_eq_averageTau R hfield hB π hπ0 hπnu,
    localNormalizationMeasureBeta_eq_inv_powerLengthSlope R hfield hB π hπ0 hπnu hh hcond,
    one_le_powerLengthSlope hπnu, powerLengthRatio_tendsto π,
    localNormalizationMeasureBeta_regular_optimizer R hfield hB π hπ0 hπnu⟩

/-- A nonzero conductor into the actual normalization supplies the positive
power depth internally and yields the full exact-growth conclusion. -/
theorem conductor_exact_power_growth
    (hconductor : ∃ d : K, d ≠ 0 ∧ ∀ b : integralClosure R K, d * (b : K) ∈ R) :
    0 ≤ localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ∧
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ≤ 1 ∧
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu =
      localNormalizationAverageTau R hfield hB π hπ0 hπnu ∧
    ENNReal.ofReal (localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu) =
      (powerLengthSlope π)⁻¹ ∧
    1 ≤ powerLengthSlope π ∧
    Tendsto (powerLengthRatio π) atTop (𝓝 (powerLengthSlope π)) ∧
    ∃ μ : LocalNormalizationProbabilityMeasure R K,
      localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ =
        localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu := by
  obtain ⟨h, hh, hcond⟩ := exists_localNormalization_power_conductor
    R hfield hB π hπ0 hπnu hconductor
  exact exact_power_growth R hfield hB π hπ0 hπnu hh hcond

end HereditaryAtomicity
