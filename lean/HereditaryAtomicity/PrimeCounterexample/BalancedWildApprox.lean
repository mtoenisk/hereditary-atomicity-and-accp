import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Leading term of a prime-to-characteristic power in the balanced split

The first nonscalar term of a good Frobenius approximation survives on raising
the input to a power prime to the characteristic. Its coefficient changes by
the exponent times a nonzero Frobenius power, also over imperfect residues.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem geom_sum_residue (v : Valuation K Γ) {t : K} (ht : v (t - 1) < 1)
    (n : ℕ) : v ((∑ i ∈ Finset.range n, t ^ i) - (n : K)) < 1 := by
  have ht' : v t = 1 := by
    simpa only [map_one] using v.map_eq_of_sub_lt (x := (1 : K)) (by simpa only [map_one] using ht)
  have hp (i : ℕ) : v (t ^ i - 1) < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show t ^ (i+1) - 1 = (t ^ i - 1) * t + (t - 1) by rw [pow_succ]; ring]
      exact v.map_add_lt (by simpa only [map_mul, ht', mul_one] using ih) ht
  rw [show (n : K) = ∑ _ ∈ Finset.range n, (1 : K) by simp, ← Finset.sum_sub_distrib]
  exact v.map_sum_lt one_ne_zero (fun i _ => hp i)

/-- Over a field of characteristic `p`, taking an exponent `n` prime to `p`
preserves the first obstruction to Frobenius recovery. The unit multiplying
the displayed product has residue `n` in the residue field of the valuation. -/
theorem wild_power_difference (v : Valuation K Γ) (p : ℕ) [Fact p.Prime] [CharP K p]
    {f a : K} {n : ℕ} (hn : ¬ p ∣ n) (hclose : v (f - a ^ p) < v f) :
    ∃ U : K, v U = 1 ∧ v (U - (n : K)) < 1 ∧
      f ^ n - (a ^ n) ^ p = (f - a ^ p) * (a ^ (n - 1)) ^ p * U := by
  let y := a ^ p
  have hfy : v y = v f := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact hclose)
  have hypos : 0 < v y := hfy ▸ zero_le.trans_lt hclose
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hypos
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero _))
  let t := f / y
  have ht : v (t - 1) < 1 := by
    rw [show t - 1 = (f - y) / y by dsimp [t]; field_simp, map_div₀]
    exact (div_lt_one₀ hypos).mpr (hfy ▸ hclose)
  let U : K := ∑ i ∈ Finset.range n, t ^ i
  have hU := geom_sum_residue v ht n
  let := ZMod.algebra K p
  have hnK : v (n : K) = 1 := by
    have h := FiniteField.valuation_algebraMap_eq_one v (n : ZMod p)
      (fun h => hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp h))
    simpa only [map_natCast] using h
  have hu : v U = 1 := (v.map_eq_of_sub_lt (hU.trans_eq hnK.symm)).trans hnK
  refine ⟨U, hu, hU, ?_⟩
  have he : y * t = f := by dsimp [t]; field_simp
  have hdiff : f - y = y * (t - 1) := by rw [mul_sub, he, mul_one]
  have hnp : n - 1 + 1 = n := Nat.sub_add_cancel hn0
  change f ^ n - (a ^ n) ^ p = (f - y) * (a ^ (n - 1)) ^ p * U
  rw [pow_right_comm a n p, pow_right_comm a (n-1) p]
  change f ^ n - y ^ n = (f - y) * y ^ (n - 1) * U
  calc
    f ^ n - y ^ n = y ^ n * (t ^ n - 1) := by rw [← he, mul_pow]; ring
    _ = y ^ n * ((t - 1) * U) := by rw [← mul_geom_sum]
    _ = (f - y) * y ^ (n - 1) * U := by
      rw [hdiff, show y ^ n = y ^ (n-1) * y from hnp ▸ pow_succ y (n-1)]
      ring

/-- The power difference has the predicted order, in the full value group of
the given valuation. This includes the case of a nontrivial residue extension. -/
theorem wild_power_difference_value (v : Valuation K Γ) (p : ℕ) [Fact p.Prime] [CharP K p]
    {f a : K} {n : ℕ} (hn : ¬ p ∣ n) (hclose : v (f - a ^ p) < v f) :
    v (f ^ n - (a ^ n) ^ p) = v (f - a ^ p) * (v f) ^ (n - 1) := by
  obtain ⟨U, hU, _, heq⟩ := wild_power_difference v p hn hclose
  have hfa : v (a ^ p) = v f := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact hclose)
  rw [heq, map_mul, hU, mul_one, map_mul, pow_right_comm a, map_pow, hfa]

/-- A concrete leading term whose scalar is itself a `p`th power.
Multiplying the first Frobenius remainder by this leading scalar therefore
preserves an obstruction in the residue field as well as its order class. -/
theorem wild_power_difference_leading (v : Valuation K Γ) (p : ℕ) [Fact p.Prime] [CharP K p]
    {f a : K} {n : ℕ} (hn : ¬ p ∣ n) (hclose : v (f - a ^ p) < v f) (hrem : f ≠ a ^ p) :
    v ((f ^ n - (a ^ n) ^ p) - (f - a ^ p) * ((n : K) * a ^ (n - 1)) ^ p) <
      v (f ^ n - (a ^ n) ^ p) := by
  obtain ⟨U, hu, hU, heq⟩ := wild_power_difference v p hn hclose
  have ha : a ≠ 0 := by
    rintro rfl
    simp [zero_pow (Fact.out : p.Prime).ne_zero] at hclose
  let := ZMod.algebra K p
  have hnp : (n : K) ^ p = n := by
    simpa only [map_pow, map_natCast] using congrArg (algebraMap (ZMod p) K) (ZMod.pow_card (n : ZMod p))
  let d := (f - a ^ p) * (a ^ (n - 1)) ^ p
  have hd : 0 < v d := v.pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr hrem) (pow_ne_zero _ (pow_ne_zero _ ha)))
  rw [heq, mul_pow, hnp]
  change v (d * U - (f - a ^ p) * ((n : K) * (a ^ (n - 1)) ^ p)) < v (d * U)
  rw [show (f - a ^ p) * ((n : K) * (a ^ (n - 1)) ^ p) = d * (n : K) by dsimp [d]; ring,
    ← mul_sub, map_mul v d (U - (n : K)), map_mul v d U, hu, mul_one]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hU hd

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
