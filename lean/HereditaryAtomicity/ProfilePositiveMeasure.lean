import HereditaryAtomicity.ProfileMeasureGap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Positive functionals as actual regular probabilities

A positive real functional on continuous functions on a compact Hausdorff
space, normalized on the constant one, is represented by an actual regular
Borel probability measure. No metrizability or countability is assumed.
-/

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported

namespace HereditaryAtomicity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

/-- The Riesz representation of a positive normalized continuous functional,
with probability mass and regularity recorded explicitly. -/
theorem exists_regularProbabilityMeasure_of_positive
    (L : C(X, ℝ) →L[ℝ] ℝ)
    (hpos : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ L g)
    (hone : L (1 : C(X, ℝ)) = 1) :
    ∃ μ : RegularProbabilityMeasure X,
      ∀ g : C(X, ℝ), (∫ x, g x ∂μ.toMeasure) = L g := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun g := L g.toContinuousMap
      map_add' g g' := by
        change L (g.toContinuousMap + g'.toContinuousMap) = _
        exact L.map_add _ _
      map_smul' c g := by
        change L (c • g.toContinuousMap) = c • L g.toContinuousMap
        exact L.map_smul c _
      monotone' g g' hgg' := by
        have h := hpos (g'.toContinuousMap - g.toContinuousMap) (fun x => sub_nonneg.mpr (hgg' x))
        simpa only [map_sub, sub_nonneg] using h }
  let o : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have ho : Λ o = 1 := hone
  have hmass : RealRMK.rieszMeasure Λ univ = 1 := by
    apply le_antisymm
    · have h := RealRMK.rieszMeasure_le_of_eq_one Λ
        (f := o) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
      simpa only [ho, ENNReal.ofReal_one] using h
    · have h := RealRMK.le_rieszMeasure_tsupport_subset Λ
        (f := o) (fun _ => ⟨zero_le_one, le_rfl⟩) (subset_univ _)
      simpa only [ho, ENNReal.ofReal_one] using h
  let μ : RegularProbabilityMeasure X :=
    ⟨RealRMK.rieszMeasure Λ, ⟨hmass⟩, inferInstance⟩
  refine ⟨μ, fun g => ?_⟩
  let g' : C_c(X, ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ g'

end HereditaryAtomicity
