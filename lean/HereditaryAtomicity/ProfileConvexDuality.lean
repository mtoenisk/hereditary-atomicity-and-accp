import HereditaryAtomicity.ProfileAverages
import HereditaryAtomicity.ProfilePositiveMeasure
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex profile duality for regular Borel probabilities

A positive normalized functional is obtained by separating a convex family of
nonnegative continuous functions from the open cone below its norm floor.
Riesz representation supplies an actual regular probability optimizer.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology
namespace HereditaryAtomicity

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- A convex family of nonnegative continuous functions admits a positive
normalized functional above any common lower bound on its sup norms. -/
theorem exists_positive_normalized_functional_of_convex_norm_floor
    (S : Set C(X, ℝ)) (hS : S.Nonempty) (hconv : Convex ℝ S)
    (hnonneg : ∀ g ∈ S, ∀ x, 0 ≤ g x)
    (τ : ℝ) (hτ : ∀ g ∈ S, τ ≤ ‖g‖) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ,
      (∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ L g) ∧
      L (1 : C(X, ℝ)) = 1 ∧ ∀ g ∈ S, τ ≤ L g := by
  let U : Set C(X, ℝ) := {g | ∀ x, g x < τ}
  have hUconv : Convex ℝ U := by
    intro g hg k hk a b ha hb hab x
    exact (convex_Iio τ) (hg x) (hk x) ha hb hab
  have hUopen : IsOpen U := by
    simpa only [U, Set.range_subset_iff, Set.mem_Iio] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := X) (Y := ℝ)
        (isOpen_Iio : IsOpen (Set.Iio τ)))
  have hdisj : Disjoint U S := by
    apply Set.disjoint_left.mpr
    intro g hg hgs
    apply not_lt_of_ge (hτ g hgs)
    apply g.norm_lt_iff_of_nonempty.mpr
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg g hgs x)] using hg x
  obtain ⟨L, c, hleft, hright⟩ := geometric_hahn_banach_open hUconv hUopen hconv hdisj
  have hconst (r : ℝ) : L (ContinuousMap.const X r) = r * L (1 : C(X, ℝ)) := by
    have heq : ContinuousMap.const X r = r • (1 : C(X, ℝ)) := by ext; simp
    rw [heq, map_smul, smul_eq_mul]
  have hpos (g : C(X, ℝ)) (hg : ∀ x, 0 ≤ g x) : 0 ≤ L g := by
    by_contra hnot
    have hneg : 0 < - L g := neg_pos.mpr (lt_of_not_ge hnot)
    let u : C(X, ℝ) := ContinuousMap.const X (τ - 1)
    obtain ⟨n, hn⟩ := exists_nat_gt ((c - L u) / (- L g))
    have hprod : c - L u < (n : ℝ) * (- L g) := (div_lt_iff₀ hneg).mp hn
    have hbelow : u - (n : ℝ) • g ∈ U := by
      intro x
      change τ - 1 - (n : ℝ) * g x < τ
      have : 0 ≤ (n : ℝ) * g x := mul_nonneg (Nat.cast_nonneg _) (hg x)
      linarith
    have hsep := hleft _ hbelow
    simp only [map_sub, map_smul, smul_eq_mul] at hsep
    linarith
  have hL1 : 0 < L (1 : C(X, ℝ)) := by
    have hnonneg1 : 0 ≤ L (1 : C(X, ℝ)) := hpos 1 (by intro; simp)
    by_contra hnot
    have hzero : L (1 : C(X, ℝ)) = 0 := le_antisymm (le_of_not_gt hnot) hnonneg1
    obtain ⟨g, hg⟩ := hS
    have hupper := hpos (‖g‖ • (1 : C(X, ℝ)) - g) (by
      intro x
      simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one] using
        sub_nonneg.mpr (g.apply_le_norm x))
    simp only [map_sub, map_smul, smul_eq_mul, hzero, mul_zero, zero_sub] at hupper
    have hl := hleft (ContinuousMap.const X (τ - 1)) (by intro; simp)
    rw [hconst, hzero, mul_zero] at hl
    have hr := hright g hg
    linarith
  refine ⟨(L (1 : C(X, ℝ)))⁻¹ • L, ?_, ?_, ?_⟩
  · intro g hg
    exact mul_nonneg (inv_nonneg.mpr hL1.le) (hpos g hg)
  · simp [hL1.ne']
  · intro g hg
    change τ ≤ (L (1 : C(X, ℝ)))⁻¹ * L g
    rw [mul_comm, ← div_eq_mul_inv]
    apply le_of_forall_lt
    intro r hr
    have hl := hleft (ContinuousMap.const X r) (by intro; exact hr)
    rw [hconst] at hl
    exact (lt_div_iff₀ hL1).mpr (hl.trans_le (hright g hg))

/-- Separation and Riesz representation produce an actual regular Borel
probability whose every profile integral is at least the convex norm floor. -/
theorem exists_regularProbabilityMeasure_convex_floor
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x) :
    ∃ μ : RegularProbabilityMeasure X,
      ∀ a, profileConvexTau f ≤ ∫ x, f a x ∂μ.toMeasure := by
  obtain ⟨L, hpos, hone, hfloor⟩ :=
    exists_positive_normalized_functional_of_convex_norm_floor
      (convexHull ℝ (Set.range f)) (profileConvexHull_nonempty f)
      (convex_convexHull ℝ _) (fun _ hg => profileConvexHull_nonneg f hnonneg hg)
      (profileConvexTau f) (fun _ hg => profileConvexTau_le_norm f hg)
  obtain ⟨μ, hμ⟩ := exists_regularProbabilityMeasure_of_positive L hpos hone
  refine ⟨μ, fun a => ?_⟩
  rw [hμ]
  exact hfloor (f a) (subset_convexHull ℝ _ ⟨a, rfl⟩)

/-- The convex norm infimum is attained by the literal gap of an actual
regular Borel probability. The infimum may be zero. -/
theorem profileConvexTau_regular_optimizer
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x) :
    ∃ μ : RegularProbabilityMeasure X,
      profileMeasureGap (fun a x => f a x) μ = profileConvexTau f := by
  obtain ⟨μ, hμ⟩ := exists_regularProbabilityMeasure_convex_floor f hnonneg
  refine ⟨μ, le_antisymm (profileMeasureGap_le_convexTau f hnonneg μ) ?_⟩
  exact le_ciInf hμ

/-- General compact-profile minimax: the optimal regular probability gap
is the infimum of norms of actual convex combinations. -/
theorem profileMeasureBeta_eq_convexTau
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x) :
    profileMeasureBeta (fun a x => f a x) = profileConvexTau f := by
  obtain ⟨μ, hμ⟩ := profileConvexTau_regular_optimizer f hnonneg
  refine le_antisymm (profileMeasureBeta_le_convexTau f hnonneg) ?_
  rw [← hμ]
  exact profileMeasureGap_le_beta _ (fun a => (f a).continuous) hnonneg μ

/-- The supremum over all actual regular probabilities is a maximum, with
no countability, metrizability or Dirac-optimizer assumption. -/
theorem profileMeasureBeta_regular_optimizer
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x) :
    ∃ μ : RegularProbabilityMeasure X,
      profileMeasureGap (fun a x => f a x) μ = profileMeasureBeta (fun a x => f a x) := by
  rw [profileMeasureBeta_eq_convexTau f hnonneg]
  exact profileConvexTau_regular_optimizer f hnonneg

end HereditaryAtomicity
