import HereditaryAtomicity.PrimeCounterexample.HayesEulerRecurrence
import HereditaryAtomicity.PrimeCounterexample.ReciprocalRootPowers
import Mathlib.Algebra.BigOperators.Intervals

/-! # The Euler identity for two-ended Hayes characters -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset

variable {k : Type*} [Field k] [Fintype k]

/-- The weighted prime powers give the negative power sum of the reciprocal roots in every
positive degree. The Euler and Newton recurrences have the same coefficients and unit initial term. -/
theorem hayesPrimePowerCoeff_eq_reverse_roots (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (hχ : χ ≠ 0) {N : ℕ} (hN : 0 < N) :
    hayesPrimePowerCoeff k l r χ N =
      -(((hayesLPolynomial k l r χ).reverse.roots.map (fun z => z ^ N)).sum) := by
  classical
  let P := hayesLPolynomial k l r χ
  let A := hayesPrimePowerCoeff k l r χ
  let B (j : ℕ) := -((P.reverse.roots.map (fun z => z ^ j)).sum)
  have hP : P.coeff 0 = 1 := hayesLPolynomial_coeff_zero l r χ
  have hcoeff (n : ℕ) : P.coeff n = hayesLCoeff k l r χ n := by
    simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk] using
      congrArg (PowerSeries.coeff (R := ℂ) n) (hayesLPolynomial_toPowerSeries l r χ hχ)
  have compare (n : ℕ) :
      ∑ j ∈ range n, A (j+1) * P.coeff (n-(j+1)) =
        ∑ j ∈ range n, B (j+1) * P.coeff (n-(j+1)) := by
    calc
      _ = (n : ℂ) * P.coeff n := by
        simpa only [A, hcoeff] using (hayesLCoeff_euler_recurrence l r χ n).symm
      _ = _ := by
        have h := coeff_recurrence_reverse_roots P hP n
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range] at h
        simpa only [B, Nat.add_sub_cancel, Nat.add_comm 1] using h
  have hsucc (n : ℕ) : A (n+1) = B (n+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h := compare (n+1)
      simp only [sum_range_succ, Nat.sub_self, hP, mul_one] at h
      have hprefix : ∑ j ∈ range n, A (j+1) * P.coeff (n+1-(j+1)) =
          ∑ j ∈ range n, B (j+1) * P.coeff (n+1-(j+1)) :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
      rw [hprefix] at h
      exact add_left_cancel h
  cases N with
  | zero => omega
  | succ n => exact hsucc n

/-- The exact extension-field power-sum formula for the nonprincipal Hayes characters. -/
theorem hayesPowerSumFormula (p : ℕ) [Fact p.Prime] [CharP k p] : HayesPowerSumFormula k p := by
  intro N l r _ _ F _ χ hχ
  have hcard : Fintype.card F = (Fintype.card k) ^ N := by
    simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p N
  exact (sum_extensionPointClass_eq_primePowers (NeZero.pos N) hcard l r χ).trans
    (hayesPrimePowerCoeff_eq_reverse_roots l r χ hχ (NeZero.pos N))

/-- The reciprocal-root bound alone implies the coefficient estimate used for fibre selection. -/
theorem hsuCoefficientEstimate_of_hayesRH (hrh : HayesReciprocalRootBound k) :
    HsuCoefficientEstimate k := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  exact hsuCoefficientEstimate_of_reciprocalRootBound (ringChar k)
    (hayesPowerSumFormula (ringChar k)) hrh

end HereditaryAtomicity.PrimeCounterexample
