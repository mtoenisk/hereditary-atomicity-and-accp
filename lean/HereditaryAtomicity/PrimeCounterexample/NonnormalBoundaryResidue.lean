import HereditaryAtomicity.CharTwoCounterexample.SmallDivisor
import Mathlib.RingTheory.PowerBasis

/-! # Leading coefficients under a totally ramified power-basis step -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial WithZero

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Over a totally ramified power basis whose generator has primitive pole class,
every nonzero residue at the top is represented by an old field unit. -/
theorem exists_old_unit_of_boundary_power_basis
    (v : Valuation K ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (P : PowerBasis K E)
    (hP : P.gen ≠ 0) (hscale : ∀ a : K, w (algebraMap K E a) = (v a) ^ P.dim)
    (hunit : IsUnit ((w P.gen).log : ZMod P.dim)) {z : E} (hz : w z = 1) :
    ∃ a : K, v a = 1 ∧ w (z - algebraMap K E a) < 1 := by
  classical
  obtain ⟨f,hdeg,he⟩ := P.exists_eq_aeval z
  let a := f.coeff 0
  have hs (x : K) (_hx : x ≠ 0) :
      (w (algebraMap K E x)).log = (v x).log * P.dim := by
    rw [hscale, WithZero.log_pow, nsmul_eq_mul, mul_comm]
  have hsmall : w (z - algebraMap K E a) < 1 := by
    rw [he, ← aeval_C (x := P.gen), ← map_sub, aeval_def, eval₂_eq_sum, sum_def]
    apply w.map_sum_lt one_ne_zero
    intro j hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      simpa [a] using mem_support_iff.mp hj
    have hc : (f - C a).coeff j = f.coeff j := by simp [coeff_C, hj0]
    have hjf : j ∈ f.support := mem_support_iff.mpr (hc ▸ mem_support_iff.mp hj)
    have hne := mem_support_iff.mp hjf
    have hmap := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hne
    have hprod := mul_ne_zero hmap (pow_ne_zero j hP)
    rw [hc, ← WithZero.log_lt_log (w.ne_zero_iff.mpr hprod) one_ne_zero,
      map_mul, map_pow, WithZero.log_mul (w.ne_zero_iff.mpr hmap)
        (pow_ne_zero j (w.ne_zero_iff.mpr hP)), hs _ hne, WithZero.log_pow,
      nsmul_eq_mul, WithZero.log_one]
    have hb := CharTwoCounterexample.term_pole_le_eval_pole (algebraMap K E)
      (algebraMap K E).injective w P.gen hP P.dim (fun a => (v a).log) hs hunit f hdeg hjf
    change _ ≤ (w (aeval P.gen f)).log at hb
    rw [← he, hz, WithZero.log_one] at hb
    refine lt_of_le_of_ne hb fun h => hj0 ?_
    have hm := congrArg (fun n : ℤ => (n : ZMod P.dim)) h
    push_cast at hm
    simp only [ZMod.natCast_self, mul_zero, zero_add] at hm
    have heq : (j : ZMod P.dim) = 0 := hunit.mul_right_cancel (by simpa only [zero_mul] using hm)
    simpa only [ZMod.val_natCast_of_lt ((le_natDegree_of_mem_supp _ hjf).trans_lt hdeg),
      ZMod.val_zero] using congrArg ZMod.val heq
  refine ⟨a, ?_, hsmall⟩
  have heq := w.map_eq_of_sub_lt (x := z) (y := algebraMap K E a)
    (by rwa [w.map_sub_swap, hz])
  rw [hscale,hz] at heq
  exact (pow_eq_one_iff_of_nonneg zero_le P.dim_ne_zero).mp heq

/-- Rationality of the old residue field propagates through the step, including
purely inseparable steps. Equal poles can therefore be cancelled over the same constants. -/
theorem exists_cancel_of_boundary_power_basis
    {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k K E]
    (v : Valuation K ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (P : PowerBasis K E)
    (hP : P.gen ≠ 0) (hscale : ∀ a : K, w (algebraMap K E a) = (v a) ^ P.dim)
    (hunit : IsUnit ((w P.gen).log : ZMod P.dim))
    (hold : ∀ a : K, v a = 1 → ∃ c : k, v (a - algebraMap k K c) < 1)
    {x y : E} (hy : y ≠ 0) (hxy : w x = w y) :
    ∃ c : k, w (x - algebraMap k E c * y) < w x := by
  have hvy := w.ne_zero_iff.mpr hy
  let z := x / y
  have hz : w z = 1 := by simp only [z, map_div₀, hxy, div_self hvy]
  obtain ⟨a,ha,hsmall⟩ := exists_old_unit_of_boundary_power_basis v w P hP hscale hunit hz
  obtain ⟨c,hc⟩ := hold a ha
  have hres : w (z - algebraMap k E c) < 1 := by
    rw [show z - algebraMap k E c = (z - algebraMap K E a) +
      algebraMap K E (a - algebraMap k K c) by
        rw [map_sub, ← IsScalarTower.algebraMap_apply k K E]; abel]
    apply (w.map_add _ _).trans_lt (max_lt hsmall ?_)
    rw [hscale]
    exact pow_lt_one₀ zero_le hc P.dim_ne_zero
  refine ⟨c, ?_⟩
  rw [show x - algebraMap k E c * y = (z - algebraMap k E c) * y by
    simp only [z, sub_mul, div_mul_cancel₀ _ hy], map_mul, hxy]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hres (pos_iff_ne_zero.mpr hvy)

end HereditaryAtomicity.PrimeCounterexample
