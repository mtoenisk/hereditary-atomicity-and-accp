import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Descent of a cubic from two value-and-derivative pairs

The two sites enter the denominators only through their nonzero difference.
The formulas therefore apply in every characteristic.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedHermiteDescent

open Polynomial MixedOrdinary
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A cubic with both of its first jets over an intermediate field, at two
distinct points of that field, has all four coefficients in the field. -/
theorem cubic_coefficients_mem (S : IntermediateField k L) {a z c₀ c₁ c₂ c₃ : L}
    (ha : a ∈ S) (hz : z ∈ S) (haz : a ≠ z)
    (ha₀ : (cubic c₀ c₁ c₂ c₃).eval a ∈ S) (ha₁ : (cubic c₀ c₁ c₂ c₃).derivative.eval a ∈ S)
    (hz₀ : (cubic c₀ c₁ c₂ c₃).eval z ∈ S) (hz₁ : (cubic c₀ c₁ c₂ c₃).derivative.eval z ∈ S) :
    c₀ ∈ S ∧ c₁ ∈ S ∧ c₂ ∈ S ∧ c₃ ∈ S := by
  let F := cubic c₀ c₁ c₂ c₃
  let d := z-a
  let h := F.eval z - F.eval a - F.derivative.eval a*d
  let j := F.derivative.eval z - F.derivative.eval a
  have hd : d ∈ S := S.sub_mem hz ha
  have hd0 : d ≠ 0 := sub_ne_zero.mpr haz.symm
  have hh : h ∈ S := S.sub_mem (S.sub_mem hz₀ ha₀) (S.mul_mem ha₁ hd)
  have hj : j ∈ S := S.sub_mem hz₁ ha₁
  have heval (x : L) : F.eval x = c₀+c₁*x+c₂*x^2+c₃*x^3 := by
    simp only [F, cubic, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hder (x : L) : F.derivative.eval x = c₁+2*c₂*x+3*c₃*x^2 := by
    simp only [F, cubic, derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
      eval_add, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
    ring
  have hc₃ : c₃ ∈ S := by
    have he : c₃ = (j*d-2*h)/d^3 := by
      apply (eq_div_iff (pow_ne_zero 3 hd0)).mpr
      simp only [j,h,d,hder,heval]
      ring
    rw [he]
    exact S.div_mem (S.sub_mem (S.mul_mem hj hd) (S.mul_mem (S.natCast_mem 2) hh)) (S.toSubalgebra.pow_mem hd 3)
  have hc₂ : c₂ ∈ S := by
    have he : c₂ = (3*h-j*d)/d^2-3*c₃*a := by
      apply eq_sub_iff_add_eq.mpr
      apply (eq_div_iff (pow_ne_zero 2 hd0)).mpr
      simp only [j,h,d,hder,heval]
      ring
    rw [he]
    exact S.sub_mem (S.div_mem (S.sub_mem (S.mul_mem (S.natCast_mem 3) hh)
      (S.mul_mem hj hd)) (S.toSubalgebra.pow_mem hd 2)) (S.mul_mem (S.mul_mem (S.natCast_mem 3) hc₃) ha)
  have hc₁ : c₁ ∈ S := by
    have he : c₁ = F.derivative.eval a - 2*c₂*a - 3*c₃*a^2 := by rw [hder]; ring
    rw [he]
    exact S.sub_mem (S.sub_mem ha₁ (S.mul_mem (S.mul_mem (S.natCast_mem 2) hc₂) ha))
      (S.mul_mem (S.mul_mem (S.natCast_mem 3) hc₃) (S.toSubalgebra.pow_mem ha 2))
  refine ⟨?_, hc₁, hc₂, hc₃⟩
  have he : c₀ = F.eval a - c₁*a - c₂*a^2 - c₃*a^3 := by rw [heval]; ring
  rw [he]
  exact S.sub_mem (S.sub_mem (S.sub_mem ha₀ (S.mul_mem hc₁ ha)) (S.mul_mem hc₂ (S.toSubalgebra.pow_mem ha 2)))
    (S.mul_mem hc₃ (S.toSubalgebra.pow_mem ha 3))

end HereditaryAtomicity.PrimeCounterexample.MixedHermiteDescent
