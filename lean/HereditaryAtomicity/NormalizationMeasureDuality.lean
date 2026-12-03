import HereditaryAtomicity.MeasureProfiles
import HereditaryAtomicity.NormalizationPowerConductor
import HereditaryAtomicity.ProfileAverages
import HereditaryAtomicity.ProfileConvexDuality

/-!
# Probability duality on actual normalization branches

The continuous functions here are the literal profiles of all nonzero source
nonunits. The normalization, its branches and its Borel measures are actual
objects. No hereditary atomicity, arithmetic base or residue hypothesis is used.
-/

noncomputable section
namespace HereditaryAtomicity

variable {K : Type*} [Field K] (R : Subring K)
    [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

local instance : MeasurableSpace (MaximalSpectrum (integralClosure R K)) := borel _
local instance : BorelSpace (MaximalSpectrum (integralClosure R K)) := ⟨rfl⟩

/-- Actual source profiles bundled with their proved continuity. -/
def localNormalizationContinuousSourceProfiles :
    {x : R // x ≠ 0 ∧ ¬ IsUnit x} → C(MaximalSpectrum (integralClosure R K), ℝ) :=
  fun x => ⟨localNormalizationSourceProfiles R K hfield hB π hπ0 hπnu x,
    continuous_localNormalizationProfile R K hfield hB π hπ0 hπnu
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)⟩

/-- Bundling does not change the literal source profile. -/
@[simp] theorem localNormalizationContinuousSourceProfiles_apply
    (x : {x : R // x ≠ 0 ∧ ¬ IsUnit x})
    (P : MaximalSpectrum (integralClosure R K)) :
    localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu x P =
      localNormalizationProfile R K hfield hB π hπ0 hπnu (x.val : K) P := rfl

/-- Every bundled source profile is nonnegative. -/
theorem localNormalizationContinuousSourceProfiles_nonneg
    (x : {x : R // x ≠ 0 ∧ ¬ IsUnit x})
    (P : MaximalSpectrum (integralClosure R K)) :
    0 ≤ localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu x P :=
  localNormalizationProfile_nonneg R K hfield hB π hπ0 hπnu x.val x.property.1 P

/-- The chosen source anchor has the constant-one profile. -/
@[simp] theorem localNormalizationContinuousSourceProfiles_anchor :
    localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu ⟨π, hπ0, hπnu⟩ =
      ContinuousMap.const _ 1 := by
  ext P
  exact localNormalizationProfile_self R hfield hB π hπ0 hπnu P

/-- The convex bound on the literal actual-normalization source family. -/
def localNormalizationConvexTau : ℝ := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  exact profileConvexTau
    (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)

/-- The convex bound is nonnegative without assuming a positive gap. -/
theorem localNormalizationConvexTau_nonneg :
    0 ≤ localNormalizationConvexTau R hfield hB π hπ0 hπnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨π, hπ0, hπnu⟩⟩
  exact profileConvexTau_nonneg _

/-- The anchor bounds the actual convex gap by one. -/
theorem localNormalizationConvexTau_le_one :
    localNormalizationConvexTau R hfield hB π hπ0 hπnu ≤ 1 := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  have h := profileConvexTau_le_norm
    (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)
    (subset_convexHull ℝ _ (Set.mem_range_self ⟨π, hπ0, hπnu⟩))
  rw [localNormalizationContinuousSourceProfiles_anchor] at h
  change localNormalizationConvexTau R hfield hB π hπ0 hπnu ≤ ‖(1 : C(MaximalSpectrum (integralClosure R K), ℝ))‖ at h
  simpa only [norm_one] using h

/-- The literal equal-weight finite-average gap on actual source nonunits. -/
def localNormalizationAverageTau : ℝ := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  exact profileAverageTau
    (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)

/-- The literal finite-average gap is nonnegative, including the zero case. -/
theorem localNormalizationAverageTau_nonneg :
    0 ≤ localNormalizationAverageTau R hfield hB π hπ0 hπnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨π, hπ0, hπnu⟩⟩
  exact profileAverageTau_nonneg _

/-- Actual regular-Borel probability duality on the normalization branches,
without residue, arithmetic-base, conductor or hereditary atomicity assumptions. -/
theorem localNormalizationMeasureBeta_eq_convexTau :
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu =
      localNormalizationConvexTau R hfield hB π hπ0 hπnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K π hπ0 hπnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨π, hπ0, hπnu⟩⟩
  exact profileMeasureBeta_eq_convexTau
    (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)
    (localNormalizationContinuousSourceProfiles_nonneg R hfield hB π hπ0 hπnu)

/-- The actual supremum of regular-Borel measure gaps has an actual optimizer.
No Dirac or countable-support assertion is imposed. -/
theorem localNormalizationMeasureBeta_regular_optimizer :
    ∃ μ : LocalNormalizationProbabilityMeasure R K,
      localNormalizationMeasureGap R K hfield hB π hπ0 hπnu μ =
        localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let : T2Space (MaximalSpectrum (integralClosure R K)) :=
    t2Space_localNormalizationBranches R K π hπ0 hπnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨π, hπ0, hπnu⟩⟩
  exact profileMeasureBeta_regular_optimizer
    (localNormalizationContinuousSourceProfiles R hfield hB π hπ0 hπnu)
    (localNormalizationContinuousSourceProfiles_nonneg R hfield hB π hπ0 hπnu)

/-- The actual probability gap is nonnegative. -/
theorem localNormalizationMeasureBeta_nonneg :
    0 ≤ localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu := by
  rw [localNormalizationMeasureBeta_eq_convexTau]
  exact localNormalizationConvexTau_nonneg R hfield hB π hπ0 hπnu

/-- The anchor bounds the actual optimal probability gap by one. -/
theorem localNormalizationMeasureBeta_le_one :
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ≤ 1 := by
  rw [localNormalizationMeasureBeta_eq_convexTau]
  exact localNormalizationConvexTau_le_one R hfield hB π hπ0 hπnu

/-- Finite equal-weight averages and the real convex hull give the same
canonical bound on the actual normalization source profiles. -/
theorem localNormalizationAverageTau_eq_convexTau :
    localNormalizationAverageTau R hfield hB π hπ0 hπnu =
      localNormalizationConvexTau R hfield hB π hπ0 hπnu := by
  let : CompactSpace (MaximalSpectrum (integralClosure R K)) :=
    compactSpace_localNormalizationBranches R K π hπ0 hπnu
  let : Nonempty {x : R // x ≠ 0 ∧ ¬ IsUnit x} := ⟨⟨π, hπ0, hπnu⟩⟩
  exact profileAverageTau_eq_convexTau _

/-- General-residue duality identifies the actual measure supremum with the
literal finite-average infimum. Neither conductor nor atomicity is required. -/
theorem localNormalizationMeasureBeta_eq_averageTau :
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu =
      localNormalizationAverageTau R hfield hB π hπ0 hπnu := by
  rw [localNormalizationMeasureBeta_eq_convexTau,
    localNormalizationAverageTau_eq_convexTau]

/-- Every literal finite-average bound is at most one at the infimum. -/
theorem localNormalizationAverageTau_le_one :
    localNormalizationAverageTau R hfield hB π hπ0 hπnu ≤ 1 := by
  rw [localNormalizationAverageTau_eq_convexTau]
  exact localNormalizationConvexTau_le_one R hfield hB π hπ0 hπnu

end HereditaryAtomicity
