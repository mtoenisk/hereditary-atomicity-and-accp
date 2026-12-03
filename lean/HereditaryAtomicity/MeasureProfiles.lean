import HereditaryAtomicity.BoundedDegreeFloors
import HereditaryAtomicity.ProfileMeasureGap

/-!
# Regular Borel measures on the actual normalization branch spectrum

The measurable space is precisely the Borel sigma algebra of the actual maximal
spectrum topology. Its compact Hausdorff property follows from the nonzero
source nonunit anchor. No countability or finite-branch hypothesis is used.
-/

noncomputable section
namespace HereditaryAtomicity

section Local
variable (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
  [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]

local instance : MeasurableSpace (MaximalSpectrum (integralClosure R K)) := borel _
local instance : BorelSpace (MaximalSpectrum (integralClosure R K)) := ⟨rfl⟩

/-- Regular Borel probability measures on the actual normalization branches. -/
abbrev LocalNormalizationProbabilityMeasure :=
  RegularProbabilityMeasure (MaximalSpectrum (integralClosure R K))

/-- The chosen nonzero source nonunit supplies compactness of the actual branch space. -/
theorem compactSpace_localNormalizationBranches
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    CompactSpace (MaximalSpectrum (integralClosure R K)) := by
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    krullDimLE_one_of_integral R (integralClosure R K)
  apply compactSpace_maximalSpectrum_of_nonzero_jacobson
  intro hJ
  have htJ := local_nonunit_mem_normalization_jacobson R K t htnu
  rw [hJ, Ideal.mem_bot] at htJ
  exact ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr ht0) htJ

/-- The actual branch topology is Hausdorff, without metrizability assumptions. -/
theorem t2Space_localNormalizationBranches
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    T2Space (MaximalSpectrum (integralClosure R K)) := by
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    krullDimLE_one_of_integral R (integralClosure R K)
  apply t2Space_maximalSpectrum_of_nonzero_jacobson
  intro hJ
  have htJ := local_nonunit_mem_normalization_jacobson R K t htnu
  rw [hJ, Ideal.mem_bot] at htJ
  exact ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr ht0) htJ

/-- Every nonzero fraction has a continuous profile on the actual normalization. -/
theorem continuous_localNormalizationProfile
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) {x : K} (hx : x ≠ 0) :
    Continuous (localNormalizationProfile R K hfield hB t ht0 htnu x) := by
  let B := (integralClosure R K).toSubring
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : IsScalarTower R B K := inferInstanceAs (IsScalarTower R (integralClosure R K) K)
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield : ¬ IsField B := fun h => hfield
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R B) h)
  exact continuous_branchProfile B hB hBfield
    (algebraMap R (integralClosure R K) t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R _)).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu) hx

/-- Source profiles are nonnegative; the source zero is explicitly excluded. -/
theorem localNormalizationProfile_nonneg
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (x : R) (hx : x ≠ 0) (P : MaximalSpectrum (integralClosure R K)) :
    0 ≤ localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  apply (realValuationOrder_nonneg_iff _
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx)).mpr
  exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P x

/-- The source family consists of all literal nonzero nonunits, without an
atomicity or irreducibility restriction. -/
def localNormalizationSourceProfiles
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    {x : R // x ≠ 0 ∧ ¬ IsUnit x} → MaximalSpectrum (integralClosure R K) → ℝ :=
  fun x => localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val)

/-- The infimum of integrals over all source nonzero nonunits. -/
def localNormalizationMeasureGap
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (μ : LocalNormalizationProbabilityMeasure R K) : ℝ :=
  profileMeasureGap (localNormalizationSourceProfiles R K hfield hB t ht0 htnu) μ

/-- The supremum of gaps over regular Borel probability measures. -/
def localNormalizationMeasureBeta
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) : ℝ :=
  profileMeasureBeta (localNormalizationSourceProfiles R K hfield hB t ht0 htnu)

/-- A regular Dirac probability on the actual normalization spectrum. -/
def localNormalizationDirac
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) : LocalNormalizationProbabilityMeasure R K := by
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  exact regularProbabilityDirac P

/-- The regular Dirac measure is literally the ordinary Dirac measure. -/
@[simp] theorem localNormalizationDirac_toMeasure
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) :
    (localNormalizationDirac R K t ht0 htnu P).toMeasure = MeasureTheory.Measure.dirac P := rfl

/-- Dirac gaps agree exactly with the existing actual pointwise floor. -/
theorem localNormalizationMeasureGap_dirac
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) :
    localNormalizationMeasureGap R K hfield hB t ht0 htnu
      (localNormalizationDirac R K t ht0 htnu P) =
      localNormalizationBranchFloor R K hfield hB t ht0 htnu P := by
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  exact profileMeasureGap_dirac
    (localNormalizationSourceProfiles R K hfield hB t ht0 htnu) P

/-- Every nonzero fraction profile is genuinely integrable against every
regular Borel probability measure on the normalization spectrum. -/
theorem localNormalizationProfile_integrable
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (μ : LocalNormalizationProbabilityMeasure R K) {x : K} (hx : x ≠ 0) :
    MeasureTheory.Integrable
      (localNormalizationProfile R K hfield hB t ht0 htnu x) μ.toMeasure := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K t ht0 htnu
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  have hi := (continuous_localNormalizationProfile R K hfield hB t ht0 htnu hx).continuousOn.integrableOn_compact
    (μ := μ.toMeasure) isCompact_univ
  simpa using hi

/-- Every actual regular-Borel gap is at most the existing infimum of maxima. -/
theorem localNormalizationMeasureGap_le_supFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (μ : LocalNormalizationProbabilityMeasure R K) :
    localNormalizationMeasureGap R K hfield hB t ht0 htnu μ ≤
      localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K t ht0 htnu
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨t, ht0, htnu⟩⟩
  exact profileMeasureGap_le_gamma
    (localNormalizationSourceProfiles R K hfield hB t ht0 htnu)
    (fun x => continuous_localNormalizationProfile R K hfield hB t ht0 htnu
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1))
    (fun x P => localNormalizationProfile_nonneg R K hfield hB t ht0 htnu
      x.val x.property.1 P) μ

/-- The universal regular-Borel inequality beta at most gamma. -/
theorem localNormalizationMeasureBeta_le_supFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    localNormalizationMeasureBeta R K hfield hB t ht0 htnu ≤
      localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  exact ciSup_le (localNormalizationMeasureGap_le_supFloor R K hfield hB t ht0 htnu)

/-- A proved attained branch floor identifies beta with the actual gamma.
The arithmetic and canonical clients below discharge the attainment input. -/
theorem localNormalizationMeasureBeta_eq_supFloor_of_attained
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hatt : ∃ P : MaximalSpectrum (integralClosure R K),
      localNormalizationBranchFloor R K hfield hB t ht0 htnu P =
        localNormalizationSupFloor R K hfield hB t ht0 htnu) :
    localNormalizationMeasureBeta R K hfield hB t ht0 htnu =
      localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K t ht0 htnu
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K t ht0 htnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨t, ht0, htnu⟩⟩
  obtain ⟨P, hP⟩ := hatt
  exact profileMeasureBeta_eq_gamma_of_attained
    (localNormalizationSourceProfiles R K hfield hB t ht0 htnu)
    (fun x => continuous_localNormalizationProfile R K hfield hB t ht0 htnu
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1))
    (fun x Q => localNormalizationProfile_nonneg R K hfield hB t ht0 htnu
      x.val x.property.1 Q) P hP

/-- Attainment gives a literal regular Dirac optimizer for the source family. -/
theorem localNormalization_exists_dirac_optimizer_of_attained
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hatt : ∃ P : MaximalSpectrum (integralClosure R K),
      localNormalizationBranchFloor R K hfield hB t ht0 htnu P =
        localNormalizationSupFloor R K hfield hB t ht0 htnu) :
    ∃ P : MaximalSpectrum (integralClosure R K),
      localNormalizationBranchFloor R K hfield hB t ht0 htnu P =
        localNormalizationSupFloor R K hfield hB t ht0 htnu ∧
      localNormalizationMeasureGap R K hfield hB t ht0 htnu
        (localNormalizationDirac R K t ht0 htnu P) =
        localNormalizationMeasureBeta R K hfield hB t ht0 htnu := by
  obtain ⟨P, hP⟩ := hatt
  refine ⟨P, hP, ?_⟩
  rw [localNormalizationMeasureGap_dirac, hP,
    localNormalizationMeasureBeta_eq_supFloor_of_attained R K hfield hB t ht0 htnu ⟨P, hP⟩]

end Local
end HereditaryAtomicity
