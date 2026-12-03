import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.Finite
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-!
# Extracting ordered supports from a chain of ratios

In the pole budget the partial sums of the normalized pole sizes of chain ratios are
bounded by the pole size of the first term. Every occurrence of a fixed ratio
coordinate has a positive cost. Thus the finite supports eventually escape
each finite prefix. The extraction below retains actual terms of the chain.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Filter
open scoped Topology

/-- In a chain with additive pole sizes, the pole size of the first term
bounds each partial sum of the ratio sizes. -/
theorem pole_budget_of_chain (size cost : ℕ → ℚ) (hsize : ∀ n, 0 ≤ size n)
    (hstep : ∀ n, size n = size (n + 1) + cost n) (N : ℕ) :
    ∑ n ∈ Finset.range N, cost n ≤ size 0 := by
  have hsum (m : ℕ) : (∑ n ∈ Finset.range m, cost n) + size m = size 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep m]
  linarith [hsum N, hsize N]

/-- Only finitely many ratios from a bounded pole-size budget can cost at least
a given positive rational number. -/
theorem eventually_lt_of_pole_budget {cost : ℕ → ℚ} {budget : ℚ}
    (hnonneg : ∀ n, 0 ≤ cost n)
    (hbudget : ∀ N, ∑ n ∈ Finset.range N, cost n ≤ budget)
    {ε : ℚ} (hε : 0 < ε) : ∀ᶠ n in atTop, cost n < ε := by
  have hs : Summable (fun n => (cost n : ℝ)) := by
    apply summable_of_sum_range_le (c := (budget : ℝ))
    · intro n
      exact_mod_cast hnonneg n
    · intro N
      exact_mod_cast hbudget N
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const hε'] with n hn
  exact_mod_cast hn

/-- When each occurrence of a coordinate pays a fixed positive pole cost, the
support of every sufficiently late ratio lies beyond any prescribed cutoff. -/
theorem eventually_support_gt_of_pole_budget (support : ℕ → Finset ℕ)
    (weight cost : ℕ → ℚ) (budget : ℚ) (hpos : ∀ j, 0 < weight j)
    (hnonneg : ∀ n, 0 ≤ cost n)
    (hbudget : ∀ N, ∑ n ∈ Finset.range N, cost n ≤ budget)
    (hcost : ∀ᶠ n in atTop, ∀ j ∈ support n, weight j ≤ cost n) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ j ∈ support n, B < j := by
  have hcut : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (B + 1), cost n < weight j :=
    (Finset.eventually_all _).mpr fun j _ =>
      eventually_lt_of_pole_budget hnonneg hbudget (hpos j)
  filter_upwards [hcut, hcost] with n hn hc
  intro j hj
  by_contra! hjB
  exact (hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjB))).not_ge (hc j hj)

/-- From frequently eligible ratios, choose a subsequence in chain order with
every support strictly to the right of every earlier support. -/
theorem exists_ordered_support_subsequence (support : ℕ → Finset ℕ)
    (hescape : ∀ B, ∀ᶠ n in atTop, ∀ j ∈ support n, B < j)
    {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧
      ∀ a b, a < b → ∀ i ∈ support (φ a), ∀ j ∈ support (φ b), i < j := by
  classical
  let prefixSupport (n : ℕ) := (Finset.range (n + 1)).biUnion support
  have step (n : ℕ) : ∃ m, P m ∧ n < m ∧
      ∀ i ∈ prefixSupport n, ∀ j ∈ support m, i < j := by
    obtain ⟨m, hm, hnm, hm'⟩ :=
      (hP.and_eventually ((eventually_gt_atTop n).and (hescape ((prefixSupport n).sup id)))).exists
    refine ⟨m, hm, hnm, fun i hi j hj => ?_⟩
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hi) (hm' j hj)
  choose successor hnextP hnextLt hnextSep using step
  obtain ⟨start, hstart⟩ := hP.exists
  let φ : ℕ → ℕ := fun n => Nat.rec start (fun _ k => successor k) n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hnextLt (φ n)
  refine ⟨φ, hφ, ?_, ?_⟩
  · rintro (_ | n)
    · exact hstart
    · exact hnextP (φ n)
  · intro a b hab i hi j hj
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
    apply hnextSep (φ b) i _ j hj
    apply Finset.mem_biUnion.mpr
    exact ⟨φ a, Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ.monotone (Nat.le_of_lt_succ hab))), hi⟩

/-- Divide all exponents on a nonempty support by their largest common power of two.
The resulting positive exponents remain bounded, and one is odd. -/
theorem exists_common_dyadic_exponent {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (e : ι → ℕ) (R : ℕ) (he : ∀ i ∈ s, 0 < e i ∧ e i ≤ R) :
    ∃ h ≤ R, (∀ i ∈ s, 2 ^ h ∣ e i) ∧
      (∀ i ∈ s, 0 < e i / 2 ^ h ∧ e i / 2 ^ h ≤ R) ∧
      ∃ i ∈ s, Odd (e i / 2 ^ h) := by
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun i => padicValNat 2 (e i)) hs
  let h := padicValNat 2 (e a)
  have hdvd (i : ι) (hi : i ∈ s) : 2 ^ h ∣ e i :=
    (padicValNat_dvd_iff_le (he i hi).1.ne').mpr (hmin i hi)
  refine ⟨h, (Nat.padicValNat_le_self (e a)).trans (he a ha).2, hdvd, ?_, a, ha, ?_⟩
  · intro i hi
    exact ⟨Nat.div_pos (Nat.le_of_dvd (he i hi).1 (hdvd i hi)) (by positivity),
      (Nat.div_le_self _ _).trans (he i hi).2⟩
  · apply Nat.not_even_iff_odd.mp
    intro heven
    apply pow_succ_padicValNat_not_dvd (p := 2) (he a ha).1.ne'
    obtain ⟨b, hb⟩ := even_iff_two_dvd.mp heven
    refine ⟨b, ?_⟩
    calc
      e a = 2 ^ h * (e a / 2 ^ h) := (Nat.mul_div_cancel' (hdvd a ha)).symm
      _ = 2 ^ (h + 1) * b := by rw [hb, pow_succ, Nat.mul_assoc]

/-- A common dyadic exponent works along a strictly ordered subsequence. The
predicate `P` carries the original ratio identities through both selections. -/
theorem exists_ordered_dyadic_subsequence (support : ℕ → Finset ℕ)
    (e : ℕ → ℕ → ℕ) (R : ℕ) (P : ℕ → Prop)
    (hescape : ∀ B, ∀ᶠ n in atTop, ∀ j ∈ support n, B < j)
    (heligible : ∃ᶠ n in atTop, P n ∧ (support n).Nonempty ∧
      ∀ j ∈ support n, 0 < e n j ∧ e n j ≤ R) :
    ∃ (h : ℕ) (φ : ℕ → ℕ), h ≤ R ∧ StrictMono φ ∧
      (∀ a b, a < b → ∀ i ∈ support (φ a), ∀ j ∈ support (φ b), i < j) ∧
      ∀ n, P (φ n) ∧ (∀ j ∈ support (φ n), 2 ^ h ∣ e (φ n) j) ∧
        (∀ j ∈ support (φ n), 0 < e (φ n) j / 2 ^ h ∧ e (φ n) j / 2 ^ h ≤ R) ∧
        ∃ j ∈ support (φ n), Odd (e (φ n) j / 2 ^ h) := by
  let good (h n : ℕ) := P n ∧ (∀ j ∈ support n, 2 ^ h ∣ e n j) ∧
    (∀ j ∈ support n, 0 < e n j / 2 ^ h ∧ e n j / 2 ^ h ≤ R) ∧
    ∃ j ∈ support n, Odd (e n j / 2 ^ h)
  have hcolors : ∃ᶠ n in atTop, ∃ h ∈ Finset.range (R + 1), good h n := by
    apply heligible.mono
    rintro n ⟨hn, hne, he⟩
    obtain ⟨h, hR, hdvd, hquot, hodd⟩ :=
      exists_common_dyadic_exponent (support n) hne (e n) R he
    exact ⟨h, Finset.mem_range.mpr (Nat.lt_succ_of_le hR), hn, hdvd, hquot, hodd⟩
  obtain ⟨h, hh, hfreq⟩ := (Finset.frequently_exists _).mp hcolors
  obtain ⟨φ, hφ, hp, hsep⟩ := exists_ordered_support_subsequence support hescape hfreq
  exact ⟨h, φ, Nat.le_of_lt_succ (Finset.mem_range.mp hh), hφ, hsep, hp⟩

section Ring

variable {k D : Type*} [Field k] [CommRing D] [Algebra k D]

/-- A weighted product with a scalar from the constant field. -/
def ratioBlock (t : ℕ → D) (s : Finset ℕ) (e : ℕ → ℕ) (c : k) : D :=
  algebraMap k D c * ∏ j ∈ s, t j ^ e j

/-- The ordered-family form of recovery from disjoint weighted products, numbering
the ordinary ratio coordinates from zero, so that `t 0` represents the first
ratio after the seed.
In characteristic two, the subring closure is the algebra generated over the
prime field, even when the individual scalars are in the larger constant field. -/
def GeneratesFromOrderedBlocks (k : Type*) [Field k] [Algebra k D]
    (t : ℕ → D) (R : ℕ) : Prop :=
  ∀ (s : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (c : ℕ → k),
    (∀ a b, a < b → ∀ i ∈ s a, ∀ j ∈ s b, i < j) →
    (∀ n, c n ≠ 0) → (∀ n, ∀ j ∈ s n, 0 < e n j ∧ e n j ≤ R) →
    (∀ n, ∃ j ∈ s n, Odd (e n j)) →
    Subring.closure (Set.range fun n => ratioBlock t (s n) (e n) (c n)) = ⊤

/-- Any subring containing the Frobenius powers of ring generators contains
the same powers of every element. -/
theorem power_mem_of_generator_powers [CharP D 2] (S : Subring D)
    (g : ℕ → D) (hgen : Subring.closure (Set.range g) = ⊤)
    (h : ℕ) (hg : ∀ n, g n ^ 2 ^ h ∈ S) (x : D) : x ^ 2 ^ h ∈ S := by
  have hle : Subring.closure (Set.range g) ≤ S.comap (iterateFrobenius D 2 h) := by
    apply Subring.closure_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hg n
  rw [hgen] at hle
  exact hle (Subring.mem_top x)

/-- Under the weighted-product generation theorem, the actual ratios generate
a subring containing one Frobenius power of the ambient ring. The scalar
roots need only belong to the perfect constant field. The given ratio
presentation is required only frequently along the chain. -/
theorem exists_power_mem_ratio_closure [CharP D 2] [CharP k 2] [PerfectRing k 2]
    (t ratio : ℕ → D) (support : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (c : ℕ → k)
    (weight cost : ℕ → ℚ) (budget : ℚ) (R : ℕ)
    (hpos : ∀ j, 0 < weight j) (hnonneg : ∀ n, 0 ≤ cost n)
    (hbudget : ∀ N, ∑ n ∈ Finset.range N, cost n ≤ budget)
    (hcost : ∀ᶠ n in atTop, ∀ j ∈ support n, weight j ≤ cost n)
    (hrep : ∃ᶠ n in atTop, (c n ≠ 0 ∧ ratio n = ratioBlock t (support n) (e n) (c n)) ∧
      (support n).Nonempty ∧ ∀ j ∈ support n, 0 < e n j ∧ e n j ≤ R)
    (hgen : GeneratesFromOrderedBlocks k t R) :
    ∃ h ≤ R, ∀ x : D, x ^ 2 ^ h ∈ Subring.closure (Set.range ratio) := by
  have hesc := eventually_support_gt_of_pole_budget support weight cost budget
    hpos hnonneg hbudget hcost
  obtain ⟨h, φ, hh, _, hsep, hφ⟩ :=
    exists_ordered_dyadic_subsequence support e R _ hesc hrep
  let root (n : ℕ) := (iterateFrobeniusEquiv k 2 h).symm (c (φ n))
  let exps (n j : ℕ) := e (φ n) j / 2 ^ h
  let g (n : ℕ) := ratioBlock t (support (φ n)) (exps n) (root n)
  have hroot (n : ℕ) : root n ^ 2 ^ h = c (φ n) :=
    (iterateFrobeniusEquiv k 2 h).apply_symm_apply _
  have hgenerate : Subring.closure (Set.range g) = ⊤ :=
    hgen _ exps root hsep (fun n => (map_ne_zero _).mpr (hφ n).1.1)
      (fun n => (hφ n).2.2.1) (fun n => (hφ n).2.2.2)
  refine ⟨h, hh, power_mem_of_generator_powers _ g hgenerate h ?_⟩
  intro n
  have hpow : g n ^ 2 ^ h = ratio (φ n) := by
    rw [(hφ n).1.2]
    simp only [g, ratioBlock, mul_pow, ← map_pow, hroot]
    congr 1
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    exact (pow_mul _ _ _).symm.trans (congrArg (fun a : ℕ => t j ^ a)
      (Nat.div_mul_cancel ((hφ n).2.1 j hj)))
  rw [hpow]
  exact Subring.subset_closure ⟨φ n, rfl⟩

/-- A chain consumer of the small-divisor theorem. Below a positive cutoff at
which the early divisor must be constant, a chain ratio has a presentation by
some scalar and weighted support. The additive size formula supplies the
coordinate cost inequality and forces these supports to be nonempty. -/
theorem exists_power_mem_ratio_closure_of_small_divisors
    [CharP D 2] [CharP k 2] [PerfectRing k 2]
    (t ratio : ℕ → D) (weight size cost : ℕ → ℚ) (R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (hweight : ∀ j, 0 < weight j) (hsize : ∀ n, 0 ≤ size n)
    (hcost : ∀ n, 0 < cost n) (hstep : ∀ n, size n = size (n + 1) + cost n)
    (hdiv : ∀ n, cost n < ε → ∃ (s : Finset ℕ) (e : ℕ → ℕ) (c : k),
      c ≠ 0 ∧ ratio n = ratioBlock t s e c ∧
      cost n = ∑ j ∈ s, (e j : ℚ) * weight j ∧ ∀ j ∈ s, 0 < e j ∧ e j ≤ R)
    (hgen : GeneratesFromOrderedBlocks k t R) :
    ∃ h ≤ R, ∀ x : D, x ^ 2 ^ h ∈ Subring.closure (Set.range ratio) := by
  classical
  have hchoose (n : ℕ) : ∃ (s : Finset ℕ) (e : ℕ → ℕ) (c : k), cost n < ε →
      c ≠ 0 ∧ ratio n = ratioBlock t s e c ∧
      cost n = ∑ j ∈ s, (e j : ℚ) * weight j ∧ ∀ j ∈ s, 0 < e j ∧ e j ≤ R := by
    by_cases hn : cost n < ε
    · obtain ⟨s, e, c, h⟩ := hdiv n hn
      exact ⟨s, e, c, fun _ => h⟩
    · exact ⟨∅, 0, 0, fun h => (hn h).elim⟩
  choose s e c hdata using hchoose
  have hbudget := pole_budget_of_chain size cost hsize hstep
  have hsmall := eventually_lt_of_pole_budget (fun n => (hcost n).le) hbudget hε
  apply exists_power_mem_ratio_closure t ratio s e c weight cost (size 0) R hweight
    (fun n => (hcost n).le) hbudget _ _ hgen
  · filter_upwards [hsmall] with n hn
    obtain ⟨_, _, hsum, he⟩ := hdata n hn
    intro j hj
    rw [hsum]
    calc
      weight j ≤ (e n j : ℚ) * weight j := by
        apply le_mul_of_one_le_left (hweight j).le
        exact_mod_cast (he j hj).1
      _ ≤ ∑ r ∈ s n, (e n r : ℚ) * weight r :=
        Finset.single_le_sum (fun r _ => mul_nonneg (Nat.cast_nonneg _) (hweight r).le) hj
  · apply Filter.Eventually.frequently
    filter_upwards [hsmall] with n hn
    obtain ⟨hc, hrep, hsum, he⟩ := hdata n hn
    refine ⟨⟨hc, hrep⟩, ?_, he⟩
    by_contra! hempty
    simp [hempty] at hsum
    exact (hcost n).ne' hsum

end Ring

end HereditaryAtomicity.CharTwoCounterexample
