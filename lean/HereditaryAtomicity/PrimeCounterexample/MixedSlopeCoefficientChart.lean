import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The three slope action on an affine open in four coefficients -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSlopeCoefficientChart
open Polynomial
open scoped Polynomial

abbrev Slopes (k : Type*) [CommRing k] := MvPolynomial (Fin 3) k
abbrev Coeff (k : Type*) [CommRing k] := MvPolynomial (Fin 4) k

variable (k : Type*) [CommRing k]

/-- The three nonconstant coefficients of the parameter cubic. -/
def slopeEmbedding : Slopes k →ₐ[k] Coeff k := MvPolynomial.rename Fin.succ

/-- Recombining a polynomial in t with slope coefficients undoes the four
coefficient reordering. In particular a polynomial in slopes is independent of t. -/
theorem reverse_C (u : Slopes k) :
    (MvPolynomial.finSuccEquiv k 3).symm (C u) = slopeEmbedding k u := by
  apply (MvPolynomial.finSuccEquiv k 3).injective
  rw [AlgEquiv.apply_symm_apply]
  have hh : (MvPolynomial.finSuccEquiv k 3).toAlgHom.comp (slopeEmbedding k) =
      IsScalarTower.toAlgHom k (Slopes k) (Slopes k)[X] := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.finSuccEquiv k 3 (MvPolynomial.rename Fin.succ (MvPolynomial.X i)) =
      Polynomial.C (MvPolynomial.X i)
    rw [MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]
  exact (DFunLike.congr_fun hh u).symm

variable (a : Coeff k)
abbrev Open := Localization.Away a

@[instance_reducible] def lineAlgebra : Algebra (Slopes k)[X] (Open k a) :=
  ((algebraMap (Coeff k) (Open k a)).comp (MvPolynomial.finSuccEquiv k 3).symm.toRingHom).toAlgebra

@[instance_reducible] def slopeAlgebra : Algebra (Slopes k) (Open k a) :=
  ((algebraMap (Coeff k) (Open k a)).comp (slopeEmbedding k).toRingHom).toAlgebra

theorem lineLocalization : letI := lineAlgebra k a
    IsLocalization.Away (MvPolynomial.finSuccEquiv k 3 a) (Open k a) := by
  let := lineAlgebra k a
  apply IsLocalization.of_ringEquiv_left (M₁ := Submonoid.powers a)
    (MvPolynomial.finSuccEquiv k 3).symm.toRingEquiv _ (fun _ => rfl)
  simp [Submonoid.map_powers]

theorem slope_line_tower : letI := lineAlgebra k a; letI := slopeAlgebra k a
    IsScalarTower (Slopes k) (Slopes k)[X] (Open k a) := by
  let := lineAlgebra k a
  let := slopeAlgebra k a
  apply IsScalarTower.of_algebraMap_eq
  intro u
  exact congrArg (algebraMap (Coeff k) (Open k a)) (reverse_C k u).symm

end HereditaryAtomicity.PrimeCounterexample.MixedSlopeCoefficientChart
