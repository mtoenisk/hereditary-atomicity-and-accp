import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget

/-! # Uniform pole budget for the two endpoint colours -/

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

/-- Both endpoints stay above seven. Each missed update retains the whole
old pole. The loss at an active step is bounded by the global dyadic budget,
regardless of which colour was most recently updated. -/
theorem two_endpoint_budget (colour : ℕ → Bool) (m M : ℕ → ℕ)
    (e : ℕ → Bool → ℝ) (y : ℕ → ℝ) (hseed : ∀ c, e 0 c = 8)
    (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (hkeep : ∀ i c, c ≠ colour i → e (i+1) c = e i c)
    (hsplit : ∀ i, e (i+1) (colour i) = e i (colour i) - y i)
    (hy : ∀ i, y i = e i (colour i) * (m i : ℝ) / (M i : ℝ)) (i : ℕ) :
    (∀ c, 7 < e i c ∧ e i c ≤ 8) ∧ 0 < y i ∧ y i < 1/(2 : ℝ)^(i+1) := by
  let worst : ℕ → ℝ := Nat.rec 8 (fun j x => x - x*(m j : ℝ)/(M j : ℝ))
  have full (j : ℕ) := CurveSchedule.endpoint_budget m M worst rfl hm hM (fun _ => rfl) j
  have den (j : ℕ) : 0 < (M j : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hM j))
  have factor (j : ℕ) : 0 ≤ 1-(m j : ℝ)/(M j : ℝ) := by
    have hle : m j ≤ M j := (Nat.le_mul_of_pos_left _ (by positivity)).trans (hM j).le
    exact sub_nonneg.mpr ((div_le_one₀ (den j)).mpr (by exact_mod_cast hle))
  have comp (j : ℕ) (c : Bool) : worst j ≤ e j c ∧ e j c ≤ 8 := by
    induction j with
    | zero => simp [worst,hseed]
    | succ j ih =>
      have hw : 0 < worst j := lt_of_lt_of_le (by positivity) (full j).1.1
      by_cases h : c = colour j
      · subst c
        rw [hsplit,hy]
        have hlo := mul_le_mul_of_nonneg_right ih.1 (factor j)
        have hhi : 0 ≤ e j (colour j)*(m j : ℝ)/(M j : ℝ) := by
          exact div_nonneg (mul_nonneg (hw.le.trans ih.1) (Nat.cast_nonneg _)) (den j).le
        refine ⟨?_,by linarith [ih.2]⟩
        change worst j-worst j*(m j : ℝ)/(M j : ℝ) ≤ _
        simpa only [mul_sub,mul_one,mul_div_assoc] using hlo
      · rw [hkeep _ _ h]
        exact ⟨(sub_le_self _ (full j).2.1.le).trans ih.1,ih.2⟩
  have hw : 7 < worst i := (lt_add_of_pos_right 7 (by positivity)).trans_le (full i).1.1
  have hc := comp i (colour i)
  have hpos : 0 < e i (colour i) := (by norm_num : (0 : ℝ) < 7).trans ((hw.trans_le hc.1))
  refine ⟨fun c => ⟨hw.trans_le (comp i c).1,(comp i c).2⟩,?_,?_⟩
  · rw [hy]
    exact div_pos (mul_pos hpos (Nat.cast_pos.mpr (hm i))) (den i)
  · rw [hy]
    apply (div_lt_div_iff₀ (den i) (by positivity)).mpr
    have h := (show ((2 : ℝ)^(i+4)) * (m i : ℝ) < (M i : ℝ) by exact_mod_cast hM i)
    rw [show i+4=(i+1)+3 by omega,pow_add] at h
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg (m i)))
      (show 0 ≤ (2 : ℝ)^(i+1) by positivity)
    norm_num at h
    nlinarith only [h,hs]

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
