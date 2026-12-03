import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceBaseEtale
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra

/-! # The parameter line of a specialized affine chart

After a specialization `U → k`, the tensor product with `U[t,1/h]` is the
localization of `k[t]` at the specialized polynomial. The polynomial action
below is compatible with both the constants and the original parameter.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart

open Polynomial
open scoped TensorProduct Polynomial

variable (U k T : Type*) [CommRing U] [CommRing k] [CommRing T]
  [Algebra U k] [Algebra U T] [Algebra U[X] T] [IsScalarTower U U[X] T]

/-- Change coefficients in the map from the original polynomial line to the chart. -/
private def tensorParameterMap : k ⊗[U] U[X] →ₐ[U] k ⊗[U] T :=
  Algebra.TensorProduct.map (AlgHom.id U k) (IsScalarTower.toAlgHom U U[X] T)

/-- The specialized polynomial action on the base-changed open line. -/
@[instance_reducible] def polynomialAlgebra : Algebra k[X] (k ⊗[U] T) :=
  ((tensorParameterMap U k T).toRingHom.comp (polyEquivTensor' U k).toRingHom).toAlgebra

theorem polynomialAlgebra_tower :
    letI := polynomialAlgebra U k T
    IsScalarTower k k[X] (k ⊗[U] T) := by
  let := polynomialAlgebra U k T
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change _ = tensorParameterMap U k T ((polyEquivTensor' U k) (algebraMap k k[X] x))
  rw [(polyEquivTensor' U k).commutes]
  simp [tensorParameterMap, Algebra.TensorProduct.algebraMap_apply]

private theorem polyEquiv_map (p : U[X]) :
    (polyEquivTensor' U k) (p.map (algebraMap U k)) = 1 ⊗ₜ[U] p := by
  apply (polyEquivTensor' U k).symm.injective
  rw [AlgEquiv.symm_apply_apply, coe_polyEquivTensor'_symm,
    polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

/-- Polynomials specialized before or after passage to the chart have the same image. -/
theorem specialization_compat (p : U[X]) :
    letI := polynomialAlgebra U k T
    (1 : k) ⊗ₜ[U] algebraMap U[X] T p = algebraMap k[X] (k ⊗[U] T) (p.map (algebraMap U k)) := by
  change _ = tensorParameterMap U k T ((polyEquivTensor' U k) _)
  rw [polyEquiv_map]
  rfl

/-- Base change at any slope preserves the presentation as a principal open of the line. -/
theorem baseLocalization (h : U[X]) [IsLocalization.Away h T] :
    letI := polynomialAlgebra U k T
    IsLocalization.Away (h.map (algebraMap U k)) (k ⊗[U] T) := by
  let := polynomialAlgebra U k T
  let := baseAlgebra U k U[X] T
  have := baseAlgebra_tower U k U[X] T
  have := IsLocalization.tensorProduct_tensorProduct_right U k (.powers h) T
    (RingHom.ext fun _ => rfl)
  refine IsLocalization.of_ringEquiv_left (polyEquivTensor' U k).toRingEquiv
    (M₁ := (Submonoid.powers h).map (Algebra.TensorProduct.includeRight (R := U) (A := k)))
    ?_ (fun _ => rfl)
  rw [Submonoid.map_powers, Submonoid.map_powers]
  exact congrArg Submonoid.powers (polyEquiv_map U k h)

/-- A nonempty specialized open line forces the image of its denominator to be nonzero. -/
theorem specialized_polynomial_ne_zero (h : U[X]) [IsLocalization.Away h T]
    [Nontrivial (k ⊗[U] T)] : h.map (algebraMap U k) ≠ 0 := by
  let := polynomialAlgebra U k T
  let := baseLocalization U k T h
  intro hh
  have hu := IsLocalization.Away.algebraMap_isUnit (S := k ⊗[U] T) (h.map (algebraMap U k))
  exact hu.ne_zero (by rw [hh, map_zero])

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart
