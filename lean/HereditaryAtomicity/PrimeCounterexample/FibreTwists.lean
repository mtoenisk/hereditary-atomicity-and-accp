import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Twists of bounded weight over a finite coordinate field

A twist has a positive power of bounded exponent in the given coordinate
field. The finite twist set is stable under powers and inversion.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

/-- The twists used with weights at most `i` over the finite coordinate
field `k`. The ambient coefficient field may be an algebraic closure. -/
noncomputable def boundedPowerTwists (k L : Type*) [Field k] [Fintype k] [Field L]
    [Algebra k L] (i : ℕ) : Finset Lˣ := by
  classical
  exact (Finset.range i).biUnion fun a =>
    Finset.univ.biUnion fun c : kˣ =>
      (nthRootsFinset (a + 1) (algebraMap k L c)).preimage
        (Units.val : Lˣ → L) Units.val_injective.injOn

variable {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L]

theorem mem_boundedPowerTwists {i : ℕ} {z : Lˣ} :
    z ∈ boundedPowerTwists k L i ↔
      ∃ d, 0 < d ∧ d ≤ i ∧ ∃ c : kˣ, (z : L) ^ d = algebraMap k L c := by
  classical
  simp only [boundedPowerTwists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
    true_and, Finset.mem_preimage, mem_nthRootsFinset (Nat.succ_pos _)]
  constructor
  · rintro ⟨a, ha, c, hc⟩
    exact ⟨a + 1, Nat.succ_pos _, ha, c, hc⟩
  · rintro ⟨_ | a, hpos, ha, c, hc⟩
    · omega
    · exact ⟨a, ha, c, hc⟩

/-- The elementary bound uses at most `d` roots of `X^d-c` per nonzero
scalar and exponent. -/
theorem card_boundedPowerTwists_le (i : ℕ) :
    (boundedPowerTwists k L i).card ≤ i ^ 2 * Fintype.card k := by
  classical
  have hfibre (a : ℕ) (c : kˣ) :
      ((nthRootsFinset (a + 1) (algebraMap k L c)).preimage
        (Units.val : Lˣ → L) Units.val_injective.injOn).card ≤ a + 1 := by
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le ..).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  unfold boundedPowerTwists
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ Finset.range i, Fintype.card k * i := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _c : kˣ, i := Finset.sum_le_sum fun c _ =>
          (hfibre a c).trans (Finset.mem_range.mp ha)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact Nat.mul_le_mul_right i (Fintype.card_le_of_injective _ Units.val_injective)
    _ = _ := by simp [pow_two, Nat.mul_left_comm, Nat.mul_comm]

theorem pow_mem_boundedPowerTwists {z : Lˣ} {i : ℕ} (hz : z ∈ boundedPowerTwists k L i)
    (m : ℕ) : z ^ m ∈ boundedPowerTwists k L i := by
  obtain ⟨d, hd, hi, c, hc⟩ := mem_boundedPowerTwists.mp hz
  refine mem_boundedPowerTwists.mpr ⟨d, hd, hi, c ^ m, ?_⟩
  simp only [Units.val_pow_eq_pow_val, map_pow]
  rw [pow_right_comm, hc]

theorem inv_mem_boundedPowerTwists {z : Lˣ} {i : ℕ} (hz : z ∈ boundedPowerTwists k L i) :
    z⁻¹ ∈ boundedPowerTwists k L i := by
  obtain ⟨d, hd, hi, c, hc⟩ := mem_boundedPowerTwists.mp hz
  refine mem_boundedPowerTwists.mpr ⟨d, hd, hi, c⁻¹, ?_⟩
  simp only [Units.val_inv_eq_inv_val, inv_pow, map_inv₀, hc]

end HereditaryAtomicity.PrimeCounterexample
