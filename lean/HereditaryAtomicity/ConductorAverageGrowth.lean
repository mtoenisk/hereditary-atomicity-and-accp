import HereditaryAtomicity.ConductorAsymptoticBounds
import HereditaryAtomicity.NormalizationMeasureDuality
import HereditaryAtomicity.RationalConvexApproximation

/-!
# Finite profile averages and conductor growth

Actual nonunit profile sums are profiles of actual products. The conductor
return inequality therefore controls every finite profile average by the
extended slope, including zero gaps and infinite growth.
-/

noncomputable section
open scoped NNReal ENNReal
namespace HereditaryAtomicity

variable {K : Type*} [Field K] (R : Subring K)
    [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

omit [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R] in
/-- Products of the actual nonzero nonunit source family are nonzero. -/
theorem sourceNonunit_multiset_prod_ne_zero
    (s : Multiset {x : R // x ≠ 0 ∧ ¬ IsUnit x}) :
    (s.map Subtype.val).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simpa only [Multiset.map_cons, Multiset.prod_cons] using mul_ne_zero a.property.1 ih

/-- Units have zero profile at every actual normalization branch. -/
theorem localNormalizationProfile_source_unit
    (a : R) (ha : IsUnit a) (P : MaximalSpectrum (integralClosure R K)) :
    localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P = 0 := by
  have hv := coefficient_unit_value R.subtype
    (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
    (localNormalizationValuations_le_one R K hfield hB π hπ0 hπnu P) ha
  change (localNormalizationValuations R K hfield hB π hπ0 hπnu P) (a : K) = 1 at hv
  simp only [localNormalizationProfile, realValuationOrder, hv,
    NNReal.coe_one, Real.log_one, neg_zero]

/-- The sum of actual nonunit profiles is the profile of their actual product. -/
theorem localNormalizationSourceProfiles_sum
    (s : Multiset {x : R // x ≠ 0 ∧ ¬ IsUnit x})
    (P : MaximalSpectrum (integralClosure R K)) :
    ((s.map (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)).sum) P =
      localNormalizationProfile R K hfield hB π hπ0 hπnu
        ((s.map Subtype.val).prod : K) P := by
  have h := Factorization.degree_prod_eq_sum
    (fun a : R => localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P)
    (fun a ha => localNormalizationProfile_source_unit R hfield hB π hπ0 hπnu a ha P)
    (fun a b ha hb => by
      change realValuationOrder _ ((a : K) * (b : K)) = _
      exact realValuationOrder_mul _ (Subtype.coe_ne_coe.mpr ha) (Subtype.coe_ne_coe.mpr hb))
    (s.map Subtype.val) (sourceNonunit_multiset_prod_ne_zero R s)
  rw [h, continuousProfile_multiset_sum_apply]
  simp only [Multiset.map_map, Function.comp_def, localNormalizationContinuousSourceProfiles_apply]

/-- A finite real power bound gives the sharp reciprocal lower bound for every
literal nonempty finite average of source nonunit profiles. -/
theorem conductor_finiteAverage_norm_lower
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (n : ℕ), 0 < n → ∀ factors : Multiset R,
      (∀ a ∈ factors, ¬ IsUnit a) → Associated factors.prod (π^n) →
      (factors.card : ℝ) ≤ (n : ℝ) * C)
    (s : Multiset {x : R // x ≠ 0 ∧ ¬ IsUnit x}) (hs : s ≠ 0) :
    let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
      compactSpace_localNormalizationBranches R K π hπ0 hπnu
    C⁻¹ ≤ ‖finiteAverage
      (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu) s‖ := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let f := localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu
  have hsnu : ∀ a ∈ s.map Subtype.val, ¬ IsUnit a := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact b.property.2
  have hu (P) : localNormalizationProfile R K hfield hB π hπ0 hπnu
      ((s.map Subtype.val).prod : K) P ≤ ‖(s.map f).sum‖ := by
    rw [← localNormalizationSourceProfiles_sum R hfield hB π hπ0 hπnu s P]
    exact ContinuousMap.apply_le_norm _ P
  have hc := conductor_product_card_le_of_linear_bound R hfield hB π hπ0 hπnu
    hh hcond C hC.le hbound (s.map Subtype.val)
    (sourceNonunit_multiset_prod_ne_zero R s) hsnu ‖(s.map f).sum‖ (norm_nonneg _) hu
  rw [Multiset.card_map] at hc
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast (Multiset.card_pos.mpr hs)
  change C⁻¹ ≤ ‖(s.card : ℝ)⁻¹ • (s.map f).sum‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le)]
  apply (inv_le_iff_one_le_mul₀ hC).mpr
  have hc' := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hspos.le)
  simpa [mul_assoc, mul_comm, mul_left_comm, hspos.ne'] using hc'

/-- The inverse finite-average gap is bounded by the actual extended power slope.
In particular, a zero average gap forces infinite growth. -/
theorem conductor_profileAverageTau_inv_le_powerLengthSlope
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
      compactSpace_localNormalizationBranches R K π hπ0 hπnu
    (ENNReal.ofReal (profileAverageTau
      (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)))⁻¹ ≤
      powerLengthSlope π := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  by_cases hfinite : powerLengthSlope π = ⊤
  · simp [hfinite]
  let C := (powerLengthSlope π).toReal
  have hone : (1 : ℝ) ≤ C := by
    simpa [C] using ENNReal.toReal_mono hfinite (one_le_powerLengthSlope hπnu)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hone
  let : Nonempty {s : Multiset {x : R // x ≠ 0 ∧ ¬ IsUnit x} // s ≠ 0} :=
    ⟨⟨{⟨π, hπ0, hπnu⟩}, by simp⟩⟩
  have hlow : C⁻¹ ≤ profileAverageTau
      (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu) := by
    apply le_ciInf
    intro s
    exact conductor_finiteAverage_norm_lower R hfield hB π hπ0 hπnu hh hcond C hC
      (fun _ hn s hnu hfac => card_le_mul_powerLengthSlope_toReal π hfinite hn s hnu hfac)
      s.val s.property
  have hlow' := ENNReal.ofReal_le_ofReal hlow
  rw [ENNReal.ofReal_inv_of_pos hC, ENNReal.ofReal_toReal hfinite] at hlow'
  simpa only [inv_inv] using ENNReal.inv_le_inv' hlow'

end HereditaryAtomicity
