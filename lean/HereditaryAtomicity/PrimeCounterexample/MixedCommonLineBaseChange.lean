import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineMap
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

/-! # Identifying the common vertical family after extending its constants -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineBaseChange

open Polynomial MixedVerticalParameters MixedCommonLineCritical
open scoped Polynomial

variable {K L : Type*} [Field K] [Field L]

/-- Extend the coefficient field of rational functions and preserve their variable. -/
def extendConstants (f : K →+* L) : RatFunc K →+* RatFunc L :=
  IsFractionRing.lift (g := (algebraMap L[X] (RatFunc L)).comp (mapRingHom f))
    ((IsFractionRing.injective L[X] (RatFunc L)).comp (Polynomial.map_injective _ f.injective))

theorem extendConstants_polynomial (f : K →+* L) (q : K[X]) :
    extendConstants f (algebraMap K[X] (RatFunc K) q) = algebraMap L[X] (RatFunc L) (q.map f) :=
  IsFractionRing.lift_algebraMap _ _

theorem extendConstants_X (f : K →+* L) : extendConstants f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, extendConstants_polynomial, map_X, RatFunc.algebraMap_X]

theorem extendConstants_C (f : K →+* L) (a : K) :
    extendConstants f (RatFunc.C a) = RatFunc.C (f a) := by
  rw [← RatFunc.algebraMap_C, extendConstants_polynomial, map_C, RatFunc.algebraMap_C]

variable (k : Type*) [Field k] [Algebra k L] [Algebra (DirectionField k) L]
    [IsScalarTower k (DirectionField k) L]

/-- The original three independent directions embedded in the field of constants. -/
def slopes (i : Fin 3) : L := algebraMap (DirectionField k) L (direction k i)

theorem slopes_independent : AlgebraicIndependent k (slopes (L := L) k) :=
  (direction_independent k).map' (f := IsScalarTower.toAlgHom k (DirectionField k) L)
    (algebraMap (DirectionField k) L).injective

/-- The coordinate-field isomorphism and any extension preserving the variable
and extending the constants give the coordinate map of the vertical pencil. -/
theorem verticalMap_eq {F : Type*} [Field F] [Algebra L[X] F] (φ : LineField k →+* F)
    (hX : φ RatFunc.X = algebraMap L[X] F X)
    (hC : ∀ d : DirectionField k, φ (RatFunc.C d) = algebraMap L[X] F (C (algebraMap _ L d))) :
    φ.comp ((fieldEquiv k).toRingHom.comp (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k))) =
      (algebraMap L[X] F).comp (verticalMap (k := k) (slopes (L := L) k)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change φ (fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.C a))) = _
    rw [fieldEquiv_C]
    change φ (RatFunc.C (algebraMap (Coefficients k) (DirectionField k) (MvPolynomial.C a))) = _
    rw [hC]
    have hc := DFunLike.congr_fun (verticalMap_comp_C (k := k) (slopes (L := L) k)) a
    change verticalMap (k := k) (slopes (L := L) k) (MvPolynomial.C a) = C (algebraMap k L a) at hc
    rw [RingHom.comp_apply, hc]
    exact congrArg (fun x : L => algebraMap L[X] F (C x))
      (IsScalarTower.algebraMap_apply k (DirectionField k) L a).symm
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change φ (fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.X 0))) =
        algebraMap L[X] F (verticalMap (k := k) (slopes (L := L) k) (MvPolynomial.X 0))
      rw [fieldEquiv_X_zero,verticalMap_zero]
      exact hX
    · change φ (fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.X j.succ))) =
        algebraMap L[X] F (verticalMap (k := k) (slopes (L := L) k) (MvPolynomial.X j.succ))
      rw [fieldEquiv_X_succ,verticalMap_succ]
      exact hC (direction k j)

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineBaseChange
