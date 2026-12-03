import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Root bounds from power-sum growth -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset Filter

/-- Applying a polynomial in the shift operator to a power sum multiplies
each exponential by the value of the polynomial at its base. -/
private theorem polynomial_shift_powerSum (s : Multiset ℂ) (P : ℂ[X]) (n : ℕ) :
    ∑ j ∈ P.support, P.coeff j * (s.map (fun x => x ^ (n + j))).sum =
      (s.map (fun x => P.eval x * x ^ n)).sum := by
  have heval (w : ℂ) :
      ∑ j ∈ P.support, P.coeff j * w ^ (n + j) = P.eval w * w ^ n := by
    rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, sum_add_distrib, ih, heval]

/-- An exponential bound on all positive power sums bounds the modulus
of every element of a finite multiset, with arbitrary multiplicities. -/
theorem norm_le_of_powerSum_growth (s : Multiset ℂ) {B : ℝ} (hB : 0 < B)
    (H : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖(s.map (fun w => w ^ n)).sum‖ ≤ C * B ^ n)
    {z : ℂ} (hz : z ∈ s) : ‖z‖ ≤ B := by
  classical
  obtain ⟨C, hC⟩ := H
  let P : ℂ[X] := ∏ w ∈ s.toFinset.erase z, (X - Polynomial.C w)
  have heval (x : ℂ) : P.eval x = ∏ w ∈ s.toFinset.erase z, (x - w) := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
  have hPz : P.eval z ≠ 0 := by
    rw [heval, prod_ne_zero_iff]
    intro w hw
    exact sub_ne_zero.mpr (ne_of_mem_erase hw).symm
  have hother (w : ℂ) (hw : w ∈ s.toFinset) (hne : w ≠ z) : P.eval w = 0 := by
    rw [heval]
    exact prod_eq_zero (mem_erase.mpr ⟨hne, hw⟩) (sub_self w)
  let A := (s.count z : ℂ) * P.eval z
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hz)) hPz)
  have hisolate (n : ℕ) : ∑ j ∈ P.support, P.coeff j *
      (s.map (fun x => x ^ (n + j))).sum = A * z ^ n := by
    rw [polynomial_shift_powerSum, Finset.sum_multiset_map_count]
    calc
      ∑ x ∈ s.toFinset, s.count x • (P.eval x * x ^ n) =
          s.count z • (P.eval z * z ^ n) := by
        apply sum_eq_single_of_mem z (Multiset.mem_toFinset.mpr hz)
        intro x hx hne
        rw [hother x hx hne, zero_mul, nsmul_zero]
      _ = A * z ^ n := by simp only [A, nsmul_eq_mul, mul_assoc]
  let D := ∑ j ∈ P.support, ‖P.coeff j‖ * (C * B ^ j)
  have hbound (n : ℕ) (hn : 0 < n) : ‖A‖ * ‖z‖ ^ n ≤ D * B ^ n := by
    calc
      ‖A‖ * ‖z‖ ^ n = ‖A * z ^ n‖ := by rw [norm_mul A (z ^ n), Complex.norm_pow]
      _ = ‖∑ j ∈ P.support, P.coeff j * (s.map (fun x => x ^ (n + j))).sum‖ :=
        congrArg norm (hisolate n).symm
      _ ≤ ∑ j ∈ P.support, ‖P.coeff j * (s.map (fun x => x ^ (n + j))).sum‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ * (C * B ^ (n + j)) := by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (n + j) (by omega)) (norm_nonneg _)
      _ = D * B ^ n := by
        dsimp only [D]
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
  by_contra! hlarge
  have hratio : 1 < ‖z‖ / B := (one_lt_div₀ hB).mpr hlarge
  have hevent := (tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop (D / ‖A‖)
  obtain ⟨n, hn, hbig⟩ := ((eventually_gt_atTop (0 : ℕ)).and hevent).exists
  have hsmall : (‖z‖ / B) ^ n ≤ D / ‖A‖ := by
    apply (le_div_iff₀ hA).mpr
    rw [div_pow, div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (pow_pos hB n)).mpr
    calc
      ‖z‖ ^ n * ‖A‖ = ‖A‖ * ‖z‖ ^ n := mul_comm _ _
      _ ≤ D * B ^ n := hbound n hn
  exact hbig.not_ge hsmall

end HereditaryAtomicity.PrimeCounterexample
