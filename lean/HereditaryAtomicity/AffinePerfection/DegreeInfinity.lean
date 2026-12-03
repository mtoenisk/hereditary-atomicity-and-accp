import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Int.WithZero
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# The degree valuation on a multivariate rational function field

The polynomial part of the valuation ring at infinity consists of the constants.
The variable type may be empty or infinite.
-/

noncomputable section

open WithZero
open scoped nonZeroDivisors

namespace HereditaryAtomicity.AffinePerfection

variable (σ k : Type*) [Field k]

/-- The multiplicative valuation of a nonzero polynomial is the exponential of its
total degree, with degree measured toward infinity. -/
def polynomialDegreeValuation : Valuation (MvPolynomial σ k) ℤᵐ⁰ := by
  classical
  refine
    { toFun := fun f => if f = 0 then 0 else WithZero.exp (f.totalDegree : ℤ)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := ?_
      map_add_le_max' := ?_ }
  · intro f g
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp [hf, hg, MvPolynomial.totalDegree_mul_of_isDomain hf hg]
  · intro f g
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [hfg]
    simp only [ite_eq_right hf, ite_eq_right hg, ite_eq_right hfg]
    rw [le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp]
    exact_mod_cast le_max_iff.mp (MvPolynomial.totalDegree_add f g)

theorem polynomialDegreeValuation_apply_of_ne_zero {f : MvPolynomial σ k} (hf : f ≠ 0) :
    polynomialDegreeValuation σ k f = WithZero.exp (f.totalDegree : ℤ) := by
  classical
  simp [polynomialDegreeValuation, hf]

/-- The extension of total degree to an arbitrary fraction-field model. -/
def degreeInfinity {K : Type*} [Field K] [Algebra (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] : Valuation K ℤᵐ⁰ :=
  (polynomialDegreeValuation σ k).extendToLocalization
    (S := (MvPolynomial σ k)⁰) (fun f hf => by
      change polynomialDegreeValuation σ k f ≠ 0
      rw [polynomialDegreeValuation_apply_of_ne_zero σ k (nonZeroDivisors.ne_zero hf)]
      exact WithZero.exp_ne_zero) K

/-- The polynomial elements regular at the infinity valuation are exactly constants. -/
theorem mem_degreeInfinity_iff_isConstant {K : Type*} [Field K]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    (f : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) K f ∈ (degreeInfinity σ k (K := K)).valuationSubring ↔
      f = MvPolynomial.C (f.coeff 0) := by
  rw [Valuation.mem_valuationSubring_iff, degreeInfinity,
    Valuation.extendToLocalization_apply_map_apply, ← MvPolynomial.totalDegree_eq_zero_iff_eq_C]
  by_cases hf : f = 0
  · simp [hf]
  rw [polynomialDegreeValuation_apply_of_ne_zero σ k hf, WithZero.exp_le_one_iff]
  simp

/-- Intersecting ordinary polynomials with the valuation ring inside the rational
function field leaves only the image of the coefficient field. -/
theorem range_inf_degreeInfinity_le_constants {K : Type*} [Field K]
    [Algebra k K] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [IsScalarTower k (MvPolynomial σ k) K] :
    (algebraMap (MvPolynomial σ k) K).range ⊓ (degreeInfinity σ k (K := K)).valuationSubring.toSubring ≤
      (algebraMap k K).range := by
  rintro _ ⟨⟨f, rfl⟩, h⟩
  have hf := (mem_degreeInfinity_iff_isConstant σ k f).mp h
  refine ⟨f.coeff 0, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) K]
  exact congrArg (algebraMap _ K) hf.symm

/-- Any available variable has value exp(1), so the infinity valuation is
nontrivial exactly in the case needed for positive-dimensional normalization. -/
theorem degreeInfinity_isNontrivial [Nonempty σ] {K : Type*} [Field K]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] :
    (degreeInfinity σ k (K := K)).IsNontrivial := by
  classical
  obtain ⟨i⟩ := ‹Nonempty σ›
  refine ⟨algebraMap (MvPolynomial σ k) K (MvPolynomial.X i), ?_, ?_⟩ <;>
    rw [degreeInfinity, Valuation.extendToLocalization_apply_map_apply,
      polynomialDegreeValuation_apply_of_ne_zero σ k (MvPolynomial.X_ne_zero i),
      MvPolynomial.totalDegree_X] <;> simp

/-- Over a nonempty variable type the degree valuation ring is a DVR. -/
theorem degreeInfinity_isDiscreteValuationRing [Nonempty σ] {K : Type*} [Field K]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] :
    IsDiscreteValuationRing (degreeInfinity σ k (K := K)).valuationSubring := by
  let : (degreeInfinity σ k (K := K)).IsNontrivial := degreeInfinity_isNontrivial σ k
  infer_instance

end HereditaryAtomicity.AffinePerfection
