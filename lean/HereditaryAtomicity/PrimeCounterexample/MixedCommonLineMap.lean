import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # The substitution map of a common vertical line -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Substitute the three chosen slopes into the universal coefficients and
retain the constant coefficient as the parameter variable. -/
def verticalMap (b : Fin 3 → L) : MvPolynomial (Fin 4) k →+* L[X] :=
  (mapRingHom (MvPolynomial.aeval b).toRingHom).comp (MvPolynomial.finSuccEquiv k 3).toRingEquiv.toRingHom

theorem verticalMap_injective {b : Fin 3 → L} (hb : AlgebraicIndependent k b) :
    Function.Injective (verticalMap (k := k) b) :=
  (Polynomial.map_injective _ (algebraicIndependent_iff_injective_aeval.mp hb)).comp
    (MvPolynomial.finSuccEquiv k 3).injective

theorem verticalMap_zero (b : Fin 3 → L) :
    verticalMap (k := k) b (MvPolynomial.X 0) = X := by
  simp [verticalMap, MvPolynomial.finSuccEquiv_X_zero]

theorem verticalMap_succ (b : Fin 3 → L) (j : Fin 3) :
    verticalMap (k := k) b (MvPolynomial.X j.succ) = C (b j) := by
  simp [verticalMap, MvPolynomial.finSuccEquiv_X_succ]

theorem verticalMap_comp_C (b : Fin 3 → L) :
    (verticalMap (k := k) b).comp MvPolynomial.C = C.comp (algebraMap k L) := by
  apply RingHom.ext
  intro x
  change ((MvPolynomial.finSuccEquiv k 3 (MvPolynomial.C x)).map (MvPolynomial.aeval b).toRingHom) = _
  rw [show MvPolynomial.finSuccEquiv k 3 (MvPolynomial.C x) = C (MvPolynomial.C x) from
    (MvPolynomial.finSuccEquiv k 3).commutes x]
  simp

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
