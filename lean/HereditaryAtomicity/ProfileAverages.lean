import HereditaryAtomicity.ProfileMeasureGap
import HereditaryAtomicity.RationalConvexApproximation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Finite averages and convex profile bounds

The convex bound is the infimum of norms of actual finite convex combinations.
Its equality with literal equally weighted finite averages permits repeated
profiles and requires no countability or finite branching assumption.
-/

noncomputable section
open Set MeasureTheory
namespace HereditaryAtomicity

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Infimum of the uniform norms of the actual convex hull of the profiles. -/
def profileConvexTau (f : A → C(X, ℝ)) : ℝ :=
  sInf (norm '' convexHull ℝ (Set.range f))

omit [CompactSpace X] in
/-- A nonempty family has a nonempty actual convex hull. -/
theorem profileConvexHull_nonempty [Nonempty A] (f : A → C(X, ℝ)) :
    (convexHull ℝ (Set.range f)).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨f a, subset_convexHull ℝ _ ⟨a, rfl⟩⟩

/-- Norms in the convex hull are bounded below by zero. -/
theorem profileConvexNorms_bddBelow (f : A → C(X, ℝ)) :
    BddBelow (norm '' convexHull ℝ (Set.range f)) :=
  ⟨0, by rintro _ ⟨g, _, rfl⟩; exact norm_nonneg g⟩

/-- The convex profile bound is nonnegative. -/
theorem profileConvexTau_nonneg [Nonempty A] (f : A → C(X, ℝ)) :
    0 ≤ profileConvexTau f := by
  apply le_csInf ((profileConvexHull_nonempty f).image _)
  rintro _ ⟨g, _, rfl⟩
  exact norm_nonneg g

/-- The convex profile bound is at most every actual convex-combination norm. -/
theorem profileConvexTau_le_norm (f : A → C(X, ℝ))
    {g : C(X, ℝ)} (hg : g ∈ convexHull ℝ (Set.range f)) :
    profileConvexTau f ≤ ‖g‖ :=
  csInf_le (profileConvexNorms_bddBelow f) ⟨g, hg, rfl⟩

omit [CompactSpace X] in
/-- Nonnegative profiles have only pointwise nonnegative convex combinations. -/
theorem profileConvexHull_nonneg (f : A → C(X, ℝ))
    (hnonneg : ∀ a x, 0 ≤ f a x) {g : C(X, ℝ)}
    (hg : g ∈ convexHull ℝ (Set.range f)) : ∀ x, 0 ≤ g x := by
  have hsubset : convexHull ℝ (Set.range f) ⊆ {k : C(X, ℝ) | ∀ x, 0 ≤ k x} := by
    apply convexHull_min
    · rintro _ ⟨a, rfl⟩
      exact hnonneg a
    · intro k hk l hl a b ha hb _ x
      exact add_nonneg (mul_nonneg ha (hk x)) (mul_nonneg hb (hl x))
  exact hsubset hg

/-- Literal infimum of the maxima of equally weighted nonempty finite averages.
The norm is the maximum because source profiles are nonnegative. -/
def profileAverageTau (f : A → C(X, ℝ)) : ℝ :=
  ⨅ s : {s : Multiset A // s ≠ 0}, ‖finiteAverage f s.val‖

/-- Every literal nonempty average bounds the infimum from above. -/
theorem profileAverageTau_le_norm (f : A → C(X, ℝ))
    (s : Multiset A) (hs : s ≠ 0) :
    profileAverageTau f ≤ ‖finiteAverage f s‖ := by
  have hb : BddBelow (Set.range (fun t : {s : Multiset A // s ≠ 0} =>
      ‖finiteAverage f t.val‖)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb ⟨s, hs⟩

/-- The equally weighted bound is nonnegative, including zero. -/
theorem profileAverageTau_nonneg [Nonempty A] (f : A → C(X, ℝ)) :
    0 ≤ profileAverageTau f := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Nonempty {s : Multiset A // s ≠ 0} := ⟨⟨{a}, by simp⟩⟩
  exact le_ciInf (fun _ => norm_nonneg _)

/-- For nonnegative continuous functions, the uniform norm is the actual maximum. -/
theorem continuousProfile_norm_eq_iSup [Nonempty X] (g : C(X, ℝ))
    (hg : ∀ x, 0 ≤ g x) : ‖g‖ = ⨆ x, g x := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  congr 1
  ext x
  exact Real.norm_of_nonneg (hg x)

/-- Equal-weight averages cannot have smaller infimum than the convex bound. -/
theorem profileConvexTau_le_averageTau [Nonempty A] (f : A → C(X, ℝ)) :
    profileConvexTau f ≤ profileAverageTau f := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Nonempty {s : Multiset A // s ≠ 0} := ⟨⟨{a}, by simp⟩⟩
  apply le_ciInf
  intro s
  exact profileConvexTau_le_norm f (finiteAverage_mem_convexHull f s.val s.property)

/-- Density of literal averages gives the reverse convex-bound comparison. -/
theorem profileAverageTau_le_convexTau [Nonempty A] (f : A → C(X, ℝ)) :
    profileAverageTau f ≤ profileConvexTau f := by
  apply le_csInf ((profileConvexHull_nonempty f).image _)
  rintro _ ⟨g, hg, rfl⟩
  have hclosed : IsClosed {k : C(X, ℝ) | profileAverageTau f ≤ ‖k‖} :=
    isClosed_le continuous_const continuous_norm
  have havg : finiteAverageSet f ⊆ {k : C(X, ℝ) | profileAverageTau f ≤ ‖k‖} := by
    rintro k ⟨s, hs, rfl⟩
    exact profileAverageTau_le_norm f s hs
  exact closure_minimal havg hclosed (convexHull_subset_closure_finiteAverageSet f hg)

/-- The convex and literal finite-average formulations have exactly the same bound. -/
theorem profileAverageTau_eq_convexTau [Nonempty A] (f : A → C(X, ℝ)) :
    profileAverageTau f = profileConvexTau f :=
  le_antisymm (profileAverageTau_le_convexTau f) (profileConvexTau_le_averageTau f)

omit [CompactSpace X] in
/-- Evaluating an actual multiset sum gives the sum of evaluations, with multiplicity. -/
theorem continuousProfile_multiset_sum_apply (f : A → C(X, ℝ))
    (s : Multiset A) (x : X) :
    ((s.map f).sum) x = (s.map (fun a => f a x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

/-- The literal average norm is its normalized maximum of the sum of profiles. -/
theorem finiteProfileAverage_norm_eq [Nonempty X] (f : A → C(X, ℝ))
    (hnonneg : ∀ a x, 0 ≤ f a x) (s : Multiset A) :
    ‖finiteAverage f s‖ = (s.card : ℝ)⁻¹ *
      (⨆ x, (s.map (fun a => f a x)).sum) := by
  have hsum : ∀ x, 0 ≤ ((s.map f).sum) x := by
    intro x
    rw [continuousProfile_multiset_sum_apply]
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hy
    exact hnonneg a x
  rw [finiteAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    continuousProfile_norm_eq_iSup _ hsum]
  simp only [continuousProfile_multiset_sum_apply]

/-- A source finite-average product ratio bounds the common infimum from above. -/
theorem profileAverageTau_le_averageMax [Nonempty X] (f : A → C(X, ℝ))
    (hnonneg : ∀ a x, 0 ≤ f a x) (s : Multiset A) (hs : s ≠ 0) :
    profileAverageTau f ≤ (⨆ x, (s.map (fun a => f a x)).sum) / (s.card : ℝ) := by
  have h := profileAverageTau_le_norm f s hs
  rw [finiteProfileAverage_norm_eq f hnonneg s] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

section Measures
variable [MeasurableSpace X] [BorelSpace X] [T2Space X]

/-- An actual probability gap is at most the integral of every convex combination. -/
theorem profileMeasureGap_le_convexIntegral [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) {g : C(X, ℝ)}
    (hg : g ∈ convexHull ℝ (Set.range f)) :
    profileMeasureGap (fun a x => f a x) μ ≤ ∫ x, g x ∂μ.toMeasure := by
  have hi (k : C(X, ℝ)) : Integrable k μ.toMeasure :=
    profile_integrable (fun k : C(X, ℝ) => (k : X → ℝ))
      (fun k => k.continuous) μ k
  have hsubset : convexHull ℝ (Set.range f) ⊆
      {k : C(X, ℝ) | profileMeasureGap (fun a x => f a x) μ ≤ ∫ x, k x ∂μ.toMeasure} := by
    apply convexHull_min
    · rintro _ ⟨a, rfl⟩
      exact profileMeasureGap_le_integral _ hnonneg μ a
    · intro k hk l hl a b ha hb hab
      change profileMeasureGap (fun a x => f a x) μ ≤
        ∫ x, a * k x + b * l x ∂μ.toMeasure
      rw [integral_add ((hi k).const_mul a) ((hi l).const_mul b),
        integral_const_mul, integral_const_mul]
      calc
        _ = (a + b) * profileMeasureGap (fun a x => f a x) μ := by rw [hab, one_mul]
        _ = a * profileMeasureGap (fun a x => f a x) μ +
            b * profileMeasureGap (fun a x => f a x) μ := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hk ha)
          (mul_le_mul_of_nonneg_left hl hb)
  exact hsubset hg

/-- Universal probability comparison with the convex uniform-norm bound. -/
theorem profileMeasureGap_le_convexTau [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x)
    (μ : RegularProbabilityMeasure X) :
    profileMeasureGap (fun a x => f a x) μ ≤ profileConvexTau f := by
  apply le_csInf ((profileConvexHull_nonempty f).image _)
  rintro _ ⟨g, hg, rfl⟩
  apply (profileMeasureGap_le_convexIntegral f hnonneg μ hg).trans
  have hi : Integrable g μ.toMeasure :=
    profile_integrable (fun k : C(X, ℝ) => (k : X → ℝ))
      (fun k => k.continuous) μ g
  calc
    (∫ x, g x ∂μ.toMeasure) ≤ ∫ _ : X, ‖g‖ ∂μ.toMeasure :=
      integral_mono hi (integrable_const _) (fun x => g.apply_le_norm x)
    _ = ‖g‖ := by simp [integral_const, measureReal_def]

/-- The optimal regular probability gap is at most the convex bound. -/
theorem profileMeasureBeta_le_convexTau [Nonempty X] [Nonempty A]
    (f : A → C(X, ℝ)) (hnonneg : ∀ a x, 0 ≤ f a x) :
    profileMeasureBeta (fun a x => f a x) ≤ profileConvexTau f :=
  ciSup_le (profileMeasureGap_le_convexTau f hnonneg)

end Measures
end HereditaryAtomicity
