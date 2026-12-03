import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryChoice
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-! # The endpoint size throughout the fixed-field tower

Round one consumes the first dyadic allowance. The input indexed by `i`
in the recurrence below takes its equation from manuscript round `i+1`.
This leaves a positive allowance after each finite prefix.
-/

open scoped WithZero

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

/-- The geometric pole recurrence, with the degree chosen at each round,
keeps every endpoint above seven and bounds every individual ratio loss. -/
theorem endpoint_budget (m M : ℕ → ℕ) (e : ℕ → ℝ) (hseed : e 0 = 8)
    (hm : ∀ i, 0 < m i) (hM : ∀ i, 2 ^ (i+4) * m i < M i)
    (hstep : ∀ i, e (i+1) = e i - e i * (m i : ℝ) / (M i : ℝ)) (i : ℕ) :
    (7 + 1 / (2 : ℝ)^i ≤ e i ∧ e i ≤ 8) ∧
      0 < e i * (m i : ℝ) / (M i : ℝ) ∧
      e i * (m i : ℝ) / (M i : ℝ) < 1 / (2 : ℝ)^(i+1) := by
  have hden (j : ℕ) : (0 : ℝ) < M j := by
    exact_mod_cast Nat.zero_lt_of_lt (hM j)
  have loss (j : ℕ) (hlo : 0 < e j) (hhi : e j ≤ 8) :
      0 < e j * (m j : ℝ) / (M j : ℝ) ∧
        e j * (m j : ℝ) / (M j : ℝ) < 1 / (2 : ℝ)^(j+1) := by
    have hm' : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm j)
    have hpow : 0 < (2 : ℝ)^(j+1) := by positivity
    refine ⟨div_pos (mul_pos hlo hm') (hden j), (div_lt_div_iff₀ (hden j) hpow).mpr ?_⟩
    have h := (show ((2 : ℝ)^(j+4)) * (m j : ℝ) < (M j : ℝ) by exact_mod_cast hM j)
    rw [show j+4 = (j+1)+3 by omega, pow_add] at h
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hm'.le) hpow.le
    norm_num at h
    nlinarith only [h, hs]
  have bounds (j : ℕ) : 7 + 1 / (2 : ℝ)^j ≤ e j ∧ e j ≤ 8 := by
    induction j with
    | zero => norm_num [hseed]
    | succ j ih =>
      have hj : 0 < e j := lt_of_lt_of_le (by positivity) ih.1
      obtain ⟨hpos, hlt⟩ := loss j hj ih.2
      have hhalf : 1 / (2 : ℝ)^j = 2 * (1 / (2 : ℝ)^(j+1)) := by
        rw [pow_succ]
        ring
      rw [hstep]
      constructor <;> linarith [ih.1, ih.2]
  refine ⟨bounds i, loss i (lt_of_lt_of_le (by positivity) (bounds i).1) (bounds i).2⟩

/-- A sequence of actual coefficient choices supplies the loss and degree
growth needed by divisor descent. Round one corresponds to index zero. -/
theorem CurveEquation.endpoint_budget_of_choices {p : ℕ} [Fact p.Prime]
    {A K ι : ℕ → Type*} [∀ i, CommRing (A i)] [∀ i, Field (K i)]
    [∀ i, Algebra (A i) (K i)] [∀ i, Fintype (ι i)]
    {a : ∀ i, A i} {v : ∀ i, Valuation (K i) ℤᵐ⁰}
    {I : ∀ i, ι i ↪ Ideal (A i)} {twists : ℕ → Finset (AlgebraicClosure (ZMod p))ˣ}
    (Q : ∀ i, CurveEquation p (a i) (v i) (I i) (twists i) (i+1))
    (e : ℕ → ℝ) (hseed : e 0 = 8)
    (hstep : ∀ i, e (i+1) = e i - e i * ((Q i).m : ℝ) / (((Q i).m + (Q i).n : ℕ) : ℝ))
    (i : ℕ) : 7 < e i ∧ e i ≤ 8 ∧
      0 < e i * ((Q i).m : ℝ) / (((Q i).m + (Q i).n : ℕ) : ℝ) ∧
      e i * ((Q i).m : ℝ) / (((Q i).m + (Q i).n : ℕ) : ℝ) < 1 / (2 : ℝ)^(i+1) := by
  obtain ⟨⟨hlo, hhi⟩, hpos, hlt⟩ := endpoint_budget (fun j => (Q j).m)
    (fun j => (Q j).m + (Q j).n) e hseed (fun j => (Q j).m_pos)
    (fun j => (Q j).loss) hstep i
  exact ⟨(lt_add_of_pos_right 7 (by positivity)).trans_le hlo, hhi, hpos, hlt⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
