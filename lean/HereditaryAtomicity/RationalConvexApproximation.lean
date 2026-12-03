import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology
namespace HereditaryAtomicity

variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The equally weighted average of a literal multiset, with repetitions. -/
def finiteAverage (f : A → E) (s : Multiset A) : E :=
  (s.card : ℝ)⁻¹ • (s.map f).sum

/-- All nonempty equally weighted finite averages. -/
def finiteAverageSet (f : A → E) : Set E :=
  {x | ∃ s : Multiset A, s ≠ 0 ∧ finiteAverage f s = x}

@[simp] theorem finiteAverage_singleton (f : A → E) (a : A) :
    finiteAverage f {a} = f a := by simp [finiteAverage]

theorem range_subset_finiteAverageSet (f : A → E) : range f ⊆ finiteAverageSet f := by
  rintro _ ⟨a, rfl⟩
  exact ⟨{a}, by simp, finiteAverage_singleton f a⟩

theorem finiteAverage_rational_mix (f : A → E) (s t : Multiset A)
    (hs : s ≠ 0) (ht : t ≠ 0) {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    finiteAverage f ((k * t.card) • s + ((n-k) * s.card) • t) =
      ((k : ℝ) / n) • finiteAverage f s +
      (1 - (k : ℝ) / n) • finiteAverage f t := by
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Multiset.card_pos.mpr hs))
  have ht0 : (t.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Multiset.card_pos.mpr ht))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : ((k * t.card) • s + ((n-k) * s.card) • t).card =
      n * s.card * t.card := by
    simp only [Multiset.card_add, Multiset.card_nsmul]
    calc
      k * t.card * s.card + (n-k) * s.card * t.card =
          (k + (n-k)) * s.card * t.card := by ring
      _ = n * s.card * t.card := by rw [Nat.add_sub_of_le hk]
  simp only [finiteAverage, hcard, Multiset.map_add, Multiset.map_nsmul,
    Multiset.sum_add, Multiset.sum_nsmul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, Nat.cast_sub hk,
    smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

theorem rational_mix_mem_finiteAverageSet (f : A → E) {x y : E}
    (hx : x ∈ finiteAverageSet f) (hy : y ∈ finiteAverageSet f)
    {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((k : ℝ) / n) • x + (1 - (k : ℝ) / n) • y ∈ finiteAverageSet f := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨(k * t.card) • s + ((n-k) * s.card) • t, ?_,
    finiteAverage_rational_mix f s t hs ht hn hk⟩
  intro hzero
  have hc := congrArg Multiset.card hzero
  simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_zero] at hc
  have hspos : 0 < s.card := Multiset.card_pos.mpr hs
  have htpos : 0 < t.card := Multiset.card_pos.mpr ht
  have heq : k * t.card * s.card + (n-k) * s.card * t.card = n * s.card * t.card := by
    calc
      _ = (k + (n-k)) * s.card * t.card := by ring
      _ = _ := by rw [Nat.add_sub_of_le hk]
  have : 0 < n * s.card * t.card := Nat.mul_pos (Nat.mul_pos hn hspos) htpos
  omega

/-- Real combinations are limits of repetitions with rational proportions. -/
theorem segment_mem_closure_finiteAverageSet (f : A → E) {x y : E}
    (hx : x ∈ finiteAverageSet f) (hy : y ∈ finiteAverageSet f)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a • x + (1-a) • y ∈ closure (finiteAverageSet f) := by
  have hcoef : Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  apply isClosed_closure.mem_of_tendsto
    ((hcoef.smul tendsto_const_nhds).add
      ((tendsto_const_nhds.sub hcoef).smul tendsto_const_nhds))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply subset_closure
  apply rational_mix_mem_finiteAverageSet f hx hy (by omega)
  have hfloor := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  have hle : (⌊a * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hle

/-- The closure of equally weighted averages is convex. -/
theorem convex_closure_finiteAverageSet (f : A → E) :
    Convex ℝ (closure (finiteAverageSet f)) := by
  intro x hx y hy a b ha hb hab
  have hba : b = 1-a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have h := map_mem_closure₂ (f := fun x y : E => a • x + b • y)
    (u := closure (finiteAverageSet f))
    (show Continuous (fun p : E × E => a • p.1 + b • p.2) by fun_prop)
    hx hy (fun x hx y hy => by
      rw [hba]
      exact segment_mem_closure_finiteAverageSet f hx hy ha ha1)
  simpa only [closure_closure] using h

/-- Literal finite equal-weight averages are dense throughout the convex hull.
No finiteness or countability hypothesis on the profile family is used. -/
theorem convexHull_subset_closure_finiteAverageSet (f : A → E) :
    convexHull ℝ (range f) ⊆ closure (finiteAverageSet f) :=
  convexHull_min ((range_subset_finiteAverageSet f).trans subset_closure)
    (convex_closure_finiteAverageSet f)

/-- Every nonempty literal average is an actual convex combination. -/
theorem finiteAverage_mem_convexHull (f : A → E) (s : Multiset A) (hs : s ≠ 0) :
    finiteAverage f s ∈ convexHull ℝ (range f) := by
  classical
  have hn : 0 < s.toList.length := by
    simpa using (Multiset.card_pos.mpr hs)
  have hsum : (∑ i : Fin s.toList.length, f (s.toList.get i)) = (s.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ s.toList.get)).sum = (s.map f).sum
    rw [← List.map_ofFn, List.ofFn_get]
    change ((s.toList : Multiset A).map f).sum = (s.map f).sum
    rw [Multiset.coe_toList]
  have h := (convex_convexHull ℝ (range f)).centerMass_mem
    (t := Finset.univ) (w := fun _ : Fin s.toList.length => (1 : ℝ))
    (z := fun i => f (s.toList.get i))
    (by intro i hi; positivity)
    (by simpa using (show (0 : ℝ) < s.toList.length by exact_mod_cast hn))
    (by intro i hi; exact subset_convexHull ℝ (range f) ⟨_, rfl⟩)
  simpa [Finset.centerMass, hsum, finiteAverage] using h

end HereditaryAtomicity
