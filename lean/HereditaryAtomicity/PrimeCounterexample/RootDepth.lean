import Mathlib.Data.Nat.Find
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.Basic

/-!
# Primitive roots at a finite stage

A positive discrete pole order bounds the depth of iterated roots,
including when the boundary residue field is imperfect.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped WithZero

variable {K : Type*} [Field K]

/-- Every power extracted in the fraction field divides the discrete pole order. -/
theorem pow_dvd_pole_order (v : Valuation K ℤᵐ⁰) {f z : K} {n : ℕ}
    (h : z ^ n = f) : (n : ℤ) ∣ WithZero.log (v f) := by
  refine ⟨WithZero.log (v z), ?_⟩
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]

/-- At a pole of positive order the fraction field contains a root of maximal
iterated root depth. Both the exponent and its maximality refer to this field. -/
theorem exists_maximal_power_root (p : ℕ) (hp : 1 < p) (v : Valuation K ℤᵐ⁰) (f : K)
    (hpole : 0 < WithZero.log (v f)) :
    ∃ (r : ℕ) (w : K), w ^ (p ^ r) = f ∧ (∀ z : K, z ^ p ≠ w) ∧
      ∀ (s : ℕ) (z : K), z ^ (p ^ s) = f → s ≤ r := by
  classical
  let rootAt (s : ℕ) := ∃ z : K, z ^ (p ^ s) = f
  let bound := (WithZero.log (v f)).toNat
  have le_bound {s : ℕ} (hs : rootAt s) : s ≤ bound := by
    obtain ⟨z, hz⟩ := hs
    have hle := Int.le_of_dvd hpole (pow_dvd_pole_order v hz)
    have hpow : p ^ s ≤ bound := by
      change p ^ s ≤ (WithZero.log (v f)).toNat
      exact_mod_cast (Int.toNat_le_toNat hle)
    exact s.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp s).trans hpow)
  let r := Nat.findGreatest rootAt bound
  have hzero : rootAt 0 := ⟨f, by simp⟩
  have hr : rootAt r := Nat.findGreatest_spec (Nat.zero_le bound) hzero
  obtain ⟨w, hw⟩ := hr
  have hmax (s : ℕ) (hs : rootAt s) : s ≤ r := Nat.le_findGreatest (le_bound hs) hs
  refine ⟨r, w, hw, ?_, fun s z hz => hmax s ⟨z, hz⟩⟩
  intro z hz
  have hmore : rootAt (r + 1) := by
    refine ⟨z, ?_⟩
    rw [pow_succ', pow_mul, hz, hw]
  exact (Nat.not_succ_le_self r) (hmax _ hmore)

/-- A maximal root of an affine element belongs to the normal finite-stage
ring. Primitivity is tested in its entire fraction field. -/
theorem exists_affine_maximal_power_root (p : ℕ) (hp : 1 < p) (A K : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : Valuation K ℤᵐ⁰) (f : A) (hpole : 0 < WithZero.log (v (algebraMap A K f))) :
    ∃ (r : ℕ) (w : A), w ^ (p ^ r) = f ∧ (∀ z : K, z ^ p ≠ algebraMap A K w) ∧
      ∀ (s : ℕ) (z : K), z ^ (p ^ s) = algebraMap A K f → s ≤ r := by
  obtain ⟨r, u, hu, hns, hmax⟩ := exists_maximal_power_root p hp v (algebraMap A K f) hpole
  have hint : IsIntegral A (u ^ (p ^ r)) := hu ▸ isIntegral_algebraMap
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (pow_pos (Nat.zero_lt_of_lt hp) r) hint
  refine ⟨r, w, (IsFractionRing.injective A K) ?_, hw ▸ hns, hmax⟩
  rw [map_pow, hw, hu]

/-- An element outside the pth powers stays outside them throughout a
separable field extension, including an infinite separable union. -/
theorem primitive_algebraMap_of_isSeparable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [CharP K p] [Algebra K L] [Algebra.IsSeparable K L] {w : K}
    (hn : ∀ z : K, z ^ p ≠ w) : ∀ y : L, y ^ p ≠ algebraMap K L w := by
  intro y hy
  have hy' : y ∈ perfectClosure K L :=
    (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, w, by simpa using hy.symm⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hy'
  obtain ⟨z, rfl⟩ := hy'
  exact hn z ((algebraMap K L).injective (by simpa using hy))

end HereditaryAtomicity.PrimeCounterexample
