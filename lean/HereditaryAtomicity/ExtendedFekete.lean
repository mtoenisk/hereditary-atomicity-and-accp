import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extended Fekete convergence

A superadditive sequence with values in the extended nonnegative reals has
normalized terms converging to their supremum over positive indices. The result
includes infinite terms and unbounded finite slopes, with no boundedness premise.
-/

noncomputable section
open Filter
open scoped ENNReal Topology

namespace HereditaryAtomicity

/-- Nonnegativity turns superadditivity into monotonicity. -/
theorem ennreal_superadditive_monotone (u : ℕ → ℝ≥0∞)
    (hu : ∀ m n, u m + u n ≤ u (m + n)) : Monotone u := by
  intro m n hmn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact le_self_add.trans (hu m r)

/-- A repeated block gives a lower bound on every arithmetic progression. -/
theorem ennreal_superadditive_mul_add_le (u : ℕ → ℝ≥0∞)
    (hu : ∀ m n, u m + u n ≤ u (m + n)) (k n r : ℕ) :
    (k : ℝ≥0∞) * u n ≤ u (k * n + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ((k + 1 : ℕ) : ℝ≥0∞) * u n = u n + (k : ℝ≥0∞) * u n := by
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ ≤ u n + u (k * n + r) := by gcongr
      _ ≤ u (n + (k * n + r)) := hu _ _
      _ = u ((k + 1) * n + r) := by congr 1; ring

/-- Every slope below one positive-index ratio is eventually below all ratios. -/
theorem ennreal_superadditive_eventually_lt_ratio
    (u : ℕ → ℝ≥0∞) (hu : ∀ m n, u m + u n ≤ u (m + n))
    {n : ℕ} (hn : 0 < n) {L : ℝ≥0∞} (hL : L < u n / n) :
    ∀ᶠ k in atTop, L < u k / k := by
  by_cases hun : u n = ∞
  · refine eventually_atTop.2 ⟨n, fun k hk => ?_⟩
    have huk : u k = ∞ := top_unique (hun ▸ ennreal_superadditive_monotone u hu hk)
    simpa [huk, hun, ENNReal.top_div_of_ne_top] using hL
  · refine Filter.Eventually.atTop_of_arithmetic hn.ne' fun r _ => ?_
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have ht := tendsto_add_mul_div_add_mul_atTop_nhds
      (0 : ℝ) (r : ℝ) (u n).toReal hnR
    have heq : ENNReal.ofReal ((u n).toReal / (n : ℝ)) = u n / n := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),
        ENNReal.ofReal_toReal hun, ENNReal.ofReal_natCast]
    rw [← heq] at hL
    filter_upwards [(ENNReal.tendsto_ofReal ht).eventually (lt_mem_nhds hL)] with k hk
    apply hk.trans_le
    calc
      ENNReal.ofReal ((0 + (u n).toReal * (k : ℝ)) / ((r : ℝ) + (n : ℝ) * k))
          ≤ ENNReal.ofReal ((u n).toReal * (k : ℝ)) /
            ENNReal.ofReal ((r : ℝ) + (n : ℝ) * k) := by
              simpa only [zero_add] using ENNReal.ofReal_div_le
                (x := (u n).toReal * (k : ℝ)) (by positivity : 0 ≤ (r : ℝ) + (n : ℝ) * k)
      _ = ((k : ℝ≥0∞) * u n) / ((n * k + r : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hun]
        simp [mul_comm, add_comm]
      _ ≤ u (n * k + r) / ((n * k + r : ℕ) : ℝ≥0∞) := by
        gcongr
        simpa only [Nat.mul_comm] using ennreal_superadditive_mul_add_le u hu k n r

/-- Extended Fekete's lemma, including infinite values and an infinite limit. -/
theorem ennreal_superadditive_tendsto (u : ℕ → ℝ≥0∞)
    (hu : ∀ m n, u m + u n ≤ u (m + n)) :
    Tendsto (fun n : ℕ => u n / n) atTop
      (𝓝 (⨆ n : ℕ, ⨆ (_ : 0 < n), u n / n)) := by
  refine tendsto_order.2 ⟨fun L hL => ?_, fun U hU => ?_⟩
  · obtain ⟨n, hn⟩ := lt_iSup_iff.mp hL
    obtain ⟨hn, hLn⟩ := lt_iSup_iff.mp hn
    exact ennreal_superadditive_eventually_lt_ratio u hu hn hLn
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (le_iSup₂ (f := fun n (_ : 0 < n) => u n / (n : ℝ≥0∞)) n hn).trans_lt hU

end HereditaryAtomicity
