import HereditaryAtomicity.PrimeCounterexample.BalancedInfinity
import HereditaryAtomicity.PrimeCounterexample.BalancedWildApprox

/-! # Cutoff for a global Frobenius approximation at a pole -/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open scoped WithZero

/-- The powered error dominates the last coordinate term for sufficiently
large auxiliary primes. Both the cutoff and the approximation are downstairs. -/
theorem eventually_power_difference_dominates {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : Valuation K ℤᵐ⁰) {f a : K}
    (hpole : 1 < v f) (hneq : f ≠ a ^ p) (hclose : v (f-a^p) < v f) :
    ∃ N : ℕ, ∀ L, N ≤ L → L.Prime →
      let n := smallExponent p L
      v f ^ (n*n) < v (f^n - (a^n)^p) ^ (p*L) := by
  let H := WithZero.log (v f)
  let R := WithZero.log (v (f-a^p))
  have hf0 : v f ≠ 0 := (zero_lt_one.trans hpole).ne'
  have hr0 : v (f-a^p) ≠ 0 := v.ne_zero_iff.mpr (sub_ne_zero.mpr hneq)
  have hH : 0 < H := by simpa [H] using (WithZero.log_lt_log one_ne_zero hf0).mpr hpole
  obtain ⟨T, hT⟩ := exists_nat_gt (6*(H-R))
  refine ⟨max 7 T, fun L hLT hL => ?_⟩
  let n := smallExponent p L
  obtain ⟨hcop, hhalf, hthird, _⟩ := smallExponent_spec hp.out hL (by omega)
  change (p*L).Coprime n at hcop
  change 2*n < p*L at hhalf
  change p*L < 3*n at hthird
  have hn : 0 < n := by omega
  have hnt := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcop).1
  have hval := wild_power_difference_value v p hnt hclose
  have hval0 : v (f ^ n - (a^n)^p) ≠ 0 := hval ▸ mul_ne_zero hr0 (pow_ne_zero _ hf0)
  apply (WithZero.log_lt_log (pow_ne_zero _ hf0) (pow_ne_zero _ hval0)).mp
  change WithZero.log (v f ^ (n*n)) < WithZero.log (v (f^n - (a^n)^p) ^ (p*L))
  simp only [WithZero.log_pow, nsmul_eq_mul, hval, WithZero.log_mul hr0 (pow_ne_zero _ hf0),
    Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  change (n : ℤ) * n * H < p * L * (R + ((n : ℤ) - 1) * H)
  have hcut : 6*(H-R) < (p : ℤ) * L := hT.trans_le (by
    exact_mod_cast (show T ≤ p*L from (le_max_right 7 T).trans (hLT.trans (Nat.le_mul_of_pos_left L hp.out.pos))))
  have hthird' : (p : ℤ) * L < 3 * n := by exact_mod_cast hthird
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hstep : 2*(H-R) < (n : ℤ)*H := by
    have hle := mul_le_mul_of_nonneg_left (show 1 ≤ H by omega) hn'.le
    omega
  have hpos : 0 ≤ R + ((n : ℤ)-1)*H := by linarith only [hstep, mul_pos hn' hH]
  calc
    (n : ℤ) * n * H = n * (n * H) := by ring
    _ < n * (2 * (R + (n-1)*H)) := by
      apply mul_lt_mul_of_pos_left _ hn'
      linarith only [hstep]
    _ = (2*n) * (R + (n-1)*H) := by ring
    _ ≤ (p*L : ℤ) * (R + (n-1)*H) := by
      apply mul_le_mul_of_nonneg_right _ hpos
      exact_mod_cast hhalf.le

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
