import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Horizontal and vertical derivatives of the weighted eliminant -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDerivative

open Polynomial MixedOrdinary
open scoped Polynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The old tangent direction extended across the ratio coordinate by keeping it fixed. -/
def coefficientDerivation (D : Derivation k A A) : Derivation k A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] theorem coefficientDerivation_coeff (D : Derivation k A A) (P : A[X]) (i : ℕ) :
    (coefficientDerivation D P).coeff i = D (P.coeff i) := rfl

@[simp] theorem coefficientDerivation_C (D : Derivation k A A) (a : A) :
    coefficientDerivation D (C a) = C (D a) := by
  ext i
  simp [coeff_C, apply_ite D]

@[simp] theorem coefficientDerivation_X (D : Derivation k A A) :
    coefficientDerivation D (X : A[X]) = 0 := by
  ext i
  simp [coeff_X, apply_ite D]

/-- The complementary tangent direction differentiates the ratio and keeps the old ring fixed. -/
def vertical : Derivation k A[X] A[X] := derivative'.restrictScalars k

@[simp] theorem vertical_apply (P : A[X]) : vertical (k := k) P = derivative P := rfl

variable {ι : Type*} [Fintype ι]

/-- The old tangent equation with arbitrary marked constant term Z. Its tagged
coefficients detect horizontal incidence independently of the cubic. -/
def horizontal (Z W : A) (m : ℕ) (h : ι → A) (slot : ι → ℕ)
    (D : Derivation k A A) : A[X] :=
  X^m * ((∑ i, C (D (h i)) * X^(slot i)) - C (D W)) + C (D Z)

/-- Each positive tag slot isolates the derivative of its single old generator. -/
theorem coeff_horizontal (Z W : A) (m : ℕ) (h : ι → A) (slot : ι → ℕ)
    (D : Derivation k A A) (hslot : Function.Injective slot) (j : ι) (hj : 0 < slot j) :
    (horizontal Z W m h slot D).coeff (m + slot j) = D (h j) := by
  classical
  have hn : slot j + m ≠ 0 := by omega
  rw [horizontal, add_comm m, coeff_add, coeff_X_pow_mul, coeff_sub]
  simp only [coeff_C, hn, hj.ne', ite_false, sub_zero, add_zero, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm (hslot.ne hij)]
  · simp

/-- The actual horizontal derivative is independent of all four cubic parameters. -/
theorem coefficientDerivation_tagged (Z W : A) (m n : ℕ) (h : ι → A) (slot : ι → ℕ)
    (c₀ c₁ c₂ c₃ : k) (D : Derivation k A A) :
    coefficientDerivation D
      (X^(m+n) + X^m * (taggedTail h slot c₀ c₁ c₂ c₃ - C W) + C Z) =
        horizontal Z W m h slot D := by
  simp [horizontal, taggedTail, cubic, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDerivative
