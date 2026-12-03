import HereditaryAtomicity.ArithmeticConductorData
import HereditaryAtomicity.BoundedDegreeFloors

/-!
# Power conductors for the actual normalization

Compact actual profiles turn a nonzero conductor into a positive power conductor.
The closed conductor threshold returns literal fractions to the source, including
at equality. These assertions need no hereditary atomicity or residue hypothesis.
-/

noncomputable section
open scoped NNReal
namespace HereditaryAtomicity

variable {K : Type*} [Field K]
    (R : Subring K) [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

/-- A literal power conductor returns every nonzero fraction at the closed
profile threshold, not merely fractions strictly above that threshold. -/
theorem localNormalization_closed_conductor_mem
    {h : ℕ} (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    {x : K} (hx : x ≠ 0)
    (hprof : ∀ P, (h : ℝ) ≤
      localNormalizationProfile R K hfield hB π hπ0 hπnu x P) : x ∈ R := by
  have hπK : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ0
  have hq : x / (π : K)^h ∈ integralClosure R K := by
    apply (mem_normalization_iff_localNormalizationProfile_nonneg R K hfield hB
      π hπ0 hπnu (div_ne_zero hx (pow_ne_zero h hπK))).mpr
    intro P
    change 0 ≤ realValuationOrder
      (localNormalizationValuations R K hfield hB π hπ0 hπnu P) (x / (π : K)^h)
    rw [realValuationOrder_div _ hx (pow_ne_zero h hπK), realValuationOrder_pow]
    change 0 ≤ localNormalizationProfile R K hfield hB π hπ0 hπnu x P -
      (h : ℝ) * localNormalizationProfile R K hfield hB π hπ0 hπnu (π : K) P
    rw [localNormalizationProfile_self R hfield hB π hπ0 hπnu P, mul_one]
    exact sub_nonneg.mpr (hprof P)
  have hr := hcond ⟨x / (π : K)^h, hq⟩
  convert hr using 1
  change x = (π : K)^h * (x / (π : K)^h)
  field_simp

/-- Positive order at one actual normalization branch excludes source units. -/
theorem not_isUnit_of_localNormalizationProfile_pos
    (x : R) (P : MaximalSpectrum (integralClosure R K))
    (hpos : 0 < localNormalizationProfile R K hfield hB π hπ0 hπnu (x : K) P) :
    ¬ IsUnit x := by
  intro hx
  have hv := coefficient_unit_value R.subtype
    (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
    (localNormalizationValuations_le_one R K hfield hB π hπ0 hπnu P) hx
  change (localNormalizationValuations R K hfield hB π hπ0 hπnu P) (x : K) = 1 at hv
  have hz : localNormalizationProfile R K hfield hB π hπ0 hπnu (x : K) P = 0 := by
    simp only [localNormalizationProfile, realValuationOrder, hv,
      NNReal.coe_one, Real.log_one, neg_zero]
  exact (ne_of_gt hpos) hz

include hfield hB hπ0 hπnu in
/-- Every nonzero conductor into the actual normalization contains a positive
power of any chosen nonzero source nonunit anchor. -/
theorem exists_localNormalization_power_conductor
    (hconductor : ∃ d : K, d ≠ 0 ∧ ∀ b : integralClosure R K, d * (b : K) ∈ R) :
    ∃ h : ℕ, 0 < h ∧ ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R := by
  obtain ⟨d, hd0, hd⟩ := hconductor
  let B := (integralClosure R K).toSubring
  let v := localNormalizationValuations R K hfield hB π hπ0 hπnu
  have hmem : ∀ x : K, x ∈ B ↔ ∀ P, v P x ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    exact (mem_normalization_iff_localNormalizationProfile_nonneg R K hfield hB
      π hπ0 hπnu hx).trans (forall_congr' (fun P => realValuationOrder_nonneg_iff (v P) hx))
  have hnorm : ∀ P, realValuationOrder (v P) (π : K) = 1 :=
    localNormalizationProfile_self R hfield hB π hπ0 hπnu
  obtain ⟨_, Pmax, hmax⟩ := localNormalizationProfile_exists_extrema
    R K hfield hB π hπ0 hπnu hd0
  have hbdd : BddAbove (Set.range (fun P => realValuationOrder (v P) d)) :=
    ⟨localNormalizationProfile R K hfield hB π hπ0 hπnu d Pmax,
      by rintro _ ⟨P, rfl⟩; exact (hmax P).2⟩
  exact exists_uniformizer_power_conductor_of_bddAbove v B R hmem
    (Subtype.coe_ne_coe.mpr hπ0) hd0 hnorm hbdd hd

/-- Failure of a positive actual sup floor supplies literal nonzero source
nonunits with simultaneously small profiles. This is only logical negation;
no countability or abstract profile-selection assumption is introduced. -/
theorem exists_uniformly_small_source_of_not_pos_supFloor
    (hnot : ¬ 0 < localNormalizationSupFloor R K hfield hB π hπ0 hπnu)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ P,
      localNormalizationProfile R K hfield hB π hπ0 hπnu (x : K) P < ε := by
  have h := mt (localNormalizationSupFloor_pos_iff R K hfield hB π hπ0 hπnu).mpr hnot
  push Not at h
  exact h ε hε

end HereditaryAtomicity
