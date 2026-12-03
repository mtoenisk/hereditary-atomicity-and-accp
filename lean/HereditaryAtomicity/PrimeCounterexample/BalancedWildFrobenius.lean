import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Coefficients of Frobenius on Laurent series

Shifting to power series gives the coefficient formula at every integer
exponent, including negative exponents at the pole.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

private theorem coeff_coe_power_pow_mul (g : PowerSeries F) (i : ℤ) :
    ((↑(g ^ p) : LaurentSeries F)).coeff ((p : ℤ) * i) =
      ((g : LaurentSeries F).coeff i) ^ p := by
  by_cases hi : i < 0
  · have hpi : (p : ℤ) * i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hp.out.pos) hi
    rw [PowerSeries.coeff_coe (g ^ p), PowerSeries.coeff_coe g, ite_eq_left hi, ite_eq_left hpi,
      zero_pow hp.out.ne_zero]
  · lift i to ℕ using (le_of_not_gt hi)
    rw [← Nat.cast_mul, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, ← PowerSeries.map_frobenius_expand p hp.out.ne_zero,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
    rfl

private theorem coeff_coe_power_pow_of_not_dvd (g : PowerSeries F) {j : ℤ} (hj : ¬(p : ℤ) ∣ j) :
    ((↑(g ^ p) : LaurentSeries F)).coeff j = 0 := by
  by_cases hneg : j < 0
  · rw [PowerSeries.coeff_coe (g ^ p), ite_eq_left hneg]
  · lift j to ℕ using (le_of_not_gt hneg)
    have hd : ¬p ∣ j := fun h => hj (by exact_mod_cast h)
    rw [LaurentSeries.coeff_coe_powerSeries, ← PowerSeries.map_frobenius_expand p hp.out.ne_zero,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]

omit hp [CharP F p] in
private theorem coeff_pow_shift (x : LaurentSeries F) (j : ℤ) :
    (x ^ p).coeff j =
      ((↑(x.powerSeriesPart ^ p) : LaurentSeries F)).coeff (j - (p : ℤ) * x.order) := by
  have h := congrArg (fun z : LaurentSeries F => (z ^ p).coeff j)
    (LaurentSeries.single_order_mul_powerSeriesPart x).symm
  simpa only [mul_pow, single_pow, one_pow, coeff_single_mul, one_mul, nsmul_eq_mul,
    PowerSeries.coe_pow] using h

/-- Frobenius raises the coefficient at an integer exponent to its p-th
power and moves it to the p-fold exponent. -/
theorem laurent_coeff_pow_mul (x : LaurentSeries F) (i : ℤ) :
    (x ^ p).coeff ((p : ℤ) * i) = (x.coeff i) ^ p := by
  rw [coeff_pow_shift, ← mul_sub, coeff_coe_power_pow_mul]
  congr 1
  have h := congrArg (fun z : LaurentSeries F => z.coeff i)
    (LaurentSeries.single_order_mul_powerSeriesPart x)
  simpa only [coeff_single_mul, one_mul] using h

/-- Exponents outside the multiples of the characteristic do not occur in
a Frobenius power. -/
theorem laurent_coeff_pow_eq_zero_of_not_dvd (x : LaurentSeries F) {j : ℤ} (hj : ¬(p : ℤ) ∣ j) :
    (x ^ p).coeff j = 0 := by
  rw [coeff_pow_shift]
  apply coeff_coe_power_pow_of_not_dvd
  exact fun h => hj ((dvd_sub_left (dvd_mul_right _ _)).mp h)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
