import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-!
# Regular probability gaps for continuous nonnegative profiles

The measure parameter is an actual Borel measure with both probability mass
and regularity certificates. Continuous real profiles on a compact space are
integrable. Their infimum of integrals is at most the infimum of their maxima.
If one point attains that infimum as its pointwise floor, its regular Dirac
measure attains the optimal probability gap. No positivity of the gap is needed.
-/

noncomputable section
open MeasureTheory Set

namespace HereditaryAtomicity

/-- An actual probability measure with a separate regularity certificate.
The measurable space is required to be the Borel space in the analytic results. -/
structure RegularProbabilityMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  toMeasure : Measure X
  isProbabilityMeasure : IsProbabilityMeasure toMeasure
  regular : Measure.Regular toMeasure

attribute [instance] RegularProbabilityMeasure.isProbabilityMeasure
  RegularProbabilityMeasure.regular

variable {X A : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A Dirac mass on a Hausdorff Borel space is regular, without metrizability
or a countability hypothesis. -/
theorem profile_dirac_regular [T2Space X] [BorelSpace X] (x : X) :
    Measure.Regular (Measure.dirac x) where
  outerRegular := by
    intro S _ r hr
    by_cases hx : x ∈ S
    · exact ⟨univ, subset_univ S, isOpen_univ, by simpa [hx] using hr⟩
    · refine ⟨{x}ᶜ, ?_, isClosed_singleton.isOpen_compl, ?_⟩
      · intro y hy hxy
        exact hx ((Set.mem_singleton_iff.mp hxy) ▸ hy)
      · simpa [hx] using hr
  innerRegular := by
    intro U _ r hr
    by_cases hx : x ∈ U
    · exact ⟨{x}, singleton_subset_iff.mpr hx, isCompact_singleton,
        by simpa [hx] using hr⟩
    · simp [hx] at hr

/-- The regular probability measure concentrated at an actual point. -/
def regularProbabilityDirac [T2Space X] [BorelSpace X] (x : X) :
    RegularProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance, profile_dirac_regular x⟩

@[simp] theorem regularProbabilityDirac_toMeasure [T2Space X] [BorelSpace X] (x : X) :
    (regularProbabilityDirac x).toMeasure = Measure.dirac x := rfl

instance regularProbabilityMeasure_nonempty [T2Space X] [BorelSpace X] [Nonempty X] :
    Nonempty (RegularProbabilityMeasure X) :=
  ⟨regularProbabilityDirac (Classical.choice ‹Nonempty X›)⟩

/-- The gap of an actual regular probability measure for the profile family. -/
def profileMeasureGap (f : A → X → ℝ) (μ : RegularProbabilityMeasure X) : ℝ :=
  ⨅ a, ∫ x, f a x ∂μ.toMeasure

/-- The supremum of gaps over actual regular probability measures. -/
def profileMeasureBeta (f : A → X → ℝ) : ℝ :=
  ⨆ μ : RegularProbabilityMeasure X, profileMeasureGap f μ

/-- The infimum of profile maxima. Compactness and continuity below ensure
that the inner supremum is a finite attained maximum. -/
def profileMeasureGamma (f : A → X → ℝ) : ℝ :=
  ⨅ a, ⨆ x, f a x

/-- A Dirac gap is the literal pointwise infimum of the same profile family. -/
@[simp] theorem profileMeasureGap_dirac [T2Space X] [BorelSpace X]
    (f : A → X → ℝ) (x : X) :
    profileMeasureGap f (regularProbabilityDirac x) = ⨅ a, f a x := by
  simp [profileMeasureGap]

section CompactProfiles

variable (f : A → X → ℝ)

omit [MeasurableSpace X] in
/-- Compactness gives a genuine finite upper bound for each profile. -/
theorem profile_bddAbove [CompactSpace X]
    (hcont : ∀ a, Continuous (f a))
    (a : A) : BddAbove (Set.range (f a)) :=
  (isCompact_range (hcont a)).bddAbove

omit [MeasurableSpace X] in
/-- The supremum of each continuous profile is attained. -/
theorem profile_max_attained [CompactSpace X] [Nonempty X]
    (hcont : ∀ a, Continuous (f a))
    (a : A) : ∃ x, f a x = ⨆ y, f a y := by
  exact (isCompact_range (hcont a)).sSup_mem (Set.range_nonempty _)

omit [MeasurableSpace X] in
/-- Nonnegativity and nonemptiness bound the family of profile maxima below. -/
theorem profile_maxima_bddBelow [CompactSpace X] [Nonempty X]

    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x) :
    BddBelow (Set.range (fun a => ⨆ x, f a x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (hnonneg a x).trans (le_ciSup (profile_bddAbove f hcont a) x)

omit [MeasurableSpace X] in
/-- Gamma is at most every actual profile maximum; its real infimum is
bounded below by the nonnegative profile hypothesis. -/
theorem profileMeasureGamma_le_max [CompactSpace X] [Nonempty X]

    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x) (a : A) :
    profileMeasureGamma f ≤ ⨆ x, f a x :=
  ciInf_le (profile_maxima_bddBelow f hcont hnonneg) a

/-- Integrability is proved before any integral comparison; no default value
for a nonintegrable Bochner integral enters the gap theorem. -/
theorem profile_integrable
    [CompactSpace X] [T2Space X] [BorelSpace X]
    (hcont : ∀ a, Continuous (f a))
    (μ : RegularProbabilityMeasure X) (a : A) :
    Integrable (f a) μ.toMeasure := by
  have hi := (hcont a).continuousOn.integrableOn_compact (μ := μ.toMeasure) isCompact_univ
  simpa using hi

/-- Every profile integral is nonnegative. -/
theorem profile_integral_nonneg
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) (a : A) :
    0 ≤ ∫ x, f a x ∂μ.toMeasure :=
  integral_nonneg (hnonneg a)

/-- Probability mass one makes the profile integral at most its maximum. -/
theorem profile_integral_le_max
    [CompactSpace X] [T2Space X] [BorelSpace X]
    (hcont : ∀ a, Continuous (f a))
    (μ : RegularProbabilityMeasure X) (a : A) :
    (∫ x, f a x ∂μ.toMeasure) ≤ ⨆ x, f a x := by
  calc
    (∫ x, f a x ∂μ.toMeasure) ≤ ∫ _ : X, (⨆ x, f a x) ∂μ.toMeasure :=
      integral_mono (profile_integrable f hcont μ a) (integrable_const _)
        (fun x => le_ciSup (profile_bddAbove f hcont a) x)
    _ = ⨆ x, f a x := by simp [integral_const, measureReal_def]

/-- Nonnegativity bounds the family of integrals from below. -/
theorem profile_integrals_bddBelow
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) :
    BddBelow (Set.range (fun a => ∫ x, f a x ∂μ.toMeasure)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact profile_integral_nonneg f hnonneg μ a

/-- The gap is nonnegative, also when its infimum is zero. -/
theorem profileMeasureGap_nonneg [Nonempty A]
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) :
    0 ≤ profileMeasureGap f μ :=
  le_ciInf (profile_integral_nonneg f hnonneg μ)

/-- Each gap is at most each profile integral. -/
theorem profileMeasureGap_le_integral
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) (a : A) :
    profileMeasureGap f μ ≤ ∫ x, f a x ∂μ.toMeasure :=
  ciInf_le (profile_integrals_bddBelow f hnonneg μ) a

/-- Universal integral comparison, before any minimum-realization input. -/
theorem profileMeasureGap_le_gamma
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) :
    profileMeasureGap f μ ≤ profileMeasureGamma f := by
  apply le_ciInf
  intro a
  exact (profileMeasureGap_le_integral f hnonneg μ a).trans
    (profile_integral_le_max f hcont μ a)

/-- The family of probability gaps has the finite upper bound gamma. -/
theorem profileMeasureGaps_bddAbove
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x) :
    BddAbove (Set.range (profileMeasureGap f)) := by
  refine ⟨profileMeasureGamma f, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact profileMeasureGap_le_gamma f hcont hnonneg μ

/-- The supremum over regular Borel probability measures is at most gamma. -/
theorem profileMeasureBeta_le_gamma
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x) :
    profileMeasureBeta f ≤ profileMeasureGamma f :=
  ciSup_le (profileMeasureGap_le_gamma f hcont hnonneg)

/-- Every actual measure's gap is bounded by beta. -/
theorem profileMeasureGap_le_beta
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) :
    profileMeasureGap f μ ≤ profileMeasureBeta f :=
  le_ciSup (profileMeasureGaps_bddAbove f hcont hnonneg) μ

/-- Beta is nonnegative; the zero-gap boundary requires no separate convention. -/
theorem profileMeasureBeta_nonneg
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x) :
    0 ≤ profileMeasureBeta f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (profileMeasureGap_nonneg f hnonneg (regularProbabilityDirac x)).trans
    (profileMeasureGap_le_beta f hcont hnonneg _)

/-- An attained pointwise floor gives exact equality of the probability gap
and the infimum of maxima, even when both sides are zero. -/
theorem profileMeasureBeta_eq_gamma_of_attained
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (x : X)
    (hx : (⨅ a, f a x) = profileMeasureGamma f) :
    profileMeasureBeta f = profileMeasureGamma f := by
  apply le_antisymm (profileMeasureBeta_le_gamma f hcont hnonneg)
  rw [← hx, ← profileMeasureGap_dirac f x]
  exact profileMeasureGap_le_beta f hcont hnonneg _

/-- The optimizing measure is the actual regular Dirac mass at the supplied
branch. This exhibits attainment of the supremum over all regular measures. -/
theorem profileMeasureGap_dirac_eq_beta_of_attained
    [CompactSpace X] [T2Space X] [BorelSpace X] [Nonempty X] [Nonempty A]
    (hcont : ∀ a, Continuous (f a))
    (hnonneg : ∀ a x, 0 ≤ f a x)
    (x : X)
    (hx : (⨅ a, f a x) = profileMeasureGamma f) :
    profileMeasureGap f (regularProbabilityDirac x) = profileMeasureBeta f := by
  rw [profileMeasureGap_dirac, hx,
    profileMeasureBeta_eq_gamma_of_attained f hcont hnonneg x hx]

end CompactProfiles
end HereditaryAtomicity
