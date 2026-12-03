import HereditaryAtomicity.DVRBase.BlockDegrees
import Mathlib.FieldTheory.Minpoly.Finite

/-! Uniform value lattices in finite extensions of an integer-valued field. -/

namespace HereditaryAtomicity.DVRBase
open scoped NNReal

/-- Every nonzero element in the actual finite extension has order in the
single factorial-denominator lattice determined by the field degree. -/
theorem finiteExtension_order_factorial_integral
    (k E : Type*) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (v : Valuation E ℝ≥0)
    (hcoeff : ∀ a : k, a ≠ 0 → ∃ z : ℤ,
      realValuationOrder v (algebraMap k E a) = z)
    (a : E) (ha : a ≠ 0) :
    ∃ z : ℤ, ((Module.finrank k E).factorial : ℝ) * realValuationOrder v a = z := by
  exact polynomial_order_factorial_integral (algebraMap k E) v (minpoly k a)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)) hcoeff (Module.finrank k E)
    (minpoly.natDegree_le a) ha (minpoly.aeval k a)

/-- The orders between zero and one in a finite extension form a finite set.
Only the base field is required to have integer orders; the extension need not
be separable or complete. -/
theorem finite_real_orders_unit_interval_of_finiteDimensional
    (k E : Type*) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (v : Valuation E ℝ≥0)
    (hcoeff : ∀ a : k, a ≠ 0 → ∃ z : ℤ,
      realValuationOrder v (algebraMap k E a) = z) :
    {r : ℝ | ∃ a : E, a ≠ 0 ∧ realValuationOrder v a = r ∧ 0 ≤ r ∧ r ≤ 1}.Finite := by
  let n := (Module.finrank k E).factorial
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.factorial_pos (Module.finrank k E)
  apply (((Set.finite_Icc (0 : ℤ) (n : ℤ)).image (fun z : ℤ => (z : ℝ) / n))).subset
  rintro r ⟨a, ha, har, hr0, hr1⟩
  obtain ⟨z, hz⟩ := finiteExtension_order_factorial_integral k E v hcoeff a ha
  change (n : ℝ) * realValuationOrder v a = z at hz
  rw [har] at hz
  refine ⟨z, ?_, ?_⟩
  · constructor
    · have h : (0 : ℝ) ≤ z := by rw [← hz]; exact mul_nonneg hn.le hr0
      exact_mod_cast h
    · have h : (z : ℝ) ≤ n := by rw [← hz]; nlinarith
      exact_mod_cast h
  · exact (div_eq_iff (ne_of_gt hn)).mpr (by linarith)

end HereditaryAtomicity.DVRBase
