import HereditaryAtomicity.PrimeCounterexample.StepanovSeparableChart
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

/-! # Generic fields of finite étale slices over a punctured line -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChartField

open Polynomial
open scoped RatFunc

variable (k S A : Type*) [Field k] [CommRing S] [CommRing A] [Algebra k[X] S] [Algebra S A]

/-- The polynomial parameter acts on the curve through the punctured line. -/
@[instance_reducible] def polynomialAlgebra : Algebra k[X] A :=
  ((algebraMap S A).comp (algebraMap k[X] S)).toAlgebra

/-- Extend a scalar action to the curve's fraction field by composition. -/
@[instance_reducible] def fractionAlgebra (R A K : Type*) [CommRing R] [CommRing A] [Field K]
    [Algebra R A] [Algebra A K] : Algebra R K :=
  ((algebraMap A K).comp (algebraMap R A)).toAlgebra

theorem constants_tower [Algebra k S] [Algebra k A] [IsScalarTower k k[X] S]
    [IsScalarTower k S A] :
    letI := polynomialAlgebra k S A
    IsScalarTower k k[X] A := by
  let := polynomialAlgebra k S A
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply k S A, IsScalarTower.algebraMap_apply k k[X] S]
  rfl

/-- Constants continue to agree with the polynomial action on the fraction field. -/
theorem fraction_constants_tower [Algebra k S] [Algebra k A] [IsScalarTower k k[X] S]
    [IsScalarTower k S A] (K : Type*) [Field K] [Algebra A K] :
    letI := polynomialAlgebra k S A
    letI := fractionAlgebra k[X] A K
    letI := fractionAlgebra k A K
    IsScalarTower k k[X] K := by
  let := polynomialAlgebra k S A
  let := fractionAlgebra k[X] A K
  let := fractionAlgebra k A K
  have := constants_tower k S A
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrArg (algebraMap A K) (IsScalarTower.algebraMap_apply k k[X] A x)

variable [IsDomain A] [Algebra.Etale S A]

/-- Flatness and nontriviality make the finite étale domain chart dominant
over the punctured line. -/
theorem polynomialMap_injective (f : k[X]) [IsLocalization.Away f S] (hf : f ≠ 0) :
    Function.Injective ((algebraMap S A).comp (algebraMap k[X] S)) := by
  let : IsDomain S := IsLocalization.Away.isDomain S hf
  exact (FaithfulSMul.algebraMap_injective S A).comp
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hf))

variable [Module.Finite S A]

/-- The specialized affine domain is a Dedekind domain and hence normal. -/
theorem chart_dedekind (f : k[X]) [IsLocalization.Away f S] (hf : f ≠ 0) :
    IsDedekindDomain A := by
  have : IsDomain S := IsLocalization.Away.isDomain S hf
  let : IsDedekindDomain S := IsLocalization.isDedekindDomain k[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf) S
  exact IsDedekindDomain.of_formallyUnramified S A

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The generic parameter gives an embedding of the rational function field. -/
@[instance_reducible] def rationalAlgebra (f : k[X]) [IsLocalization.Away f S] (hf : f ≠ 0) :
    Algebra k⟮X⟯ K :=
  (IsFractionRing.lift (K := k⟮X⟯)
    (g := (algebraMap A K).comp ((algebraMap S A).comp (algebraMap k[X] S)))
    ((IsFractionRing.injective A K).comp (polynomialMap_injective k S A f hf))).toAlgebra

omit [Module.Finite S A] in
theorem polynomial_rational_tower (f : k[X]) [IsLocalization.Away f S] (hf : f ≠ 0) :
    letI := polynomialAlgebra k S A
    letI := fractionAlgebra k[X] A K
    letI := rationalAlgebra k S A K f hf
    IsScalarTower k[X] k⟮X⟯ K := by
  let := polynomialAlgebra k S A
  let := fractionAlgebra k[X] A K
  let := rationalAlgebra k S A K f hf
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := k⟮X⟯)
      (g := (algebraMap A K).comp ((algebraMap S A).comp (algebraMap k[X] S)))
      ((IsFractionRing.injective A K).comp (polynomialMap_injective k S A f hf)) x).symm

omit [Module.Finite S A] in
/-- Localizing the polynomial line and taking the finite étale chart preserve
formal unramifiedness, giving a separable function field at its generic point. -/
theorem functionField_separable (f : k[X]) [IsLocalization.Away f S] (hf : f ≠ 0) :
    letI := rationalAlgebra k S A K f hf
    FunctionField k K ∧ Algebra.IsSeparable k⟮X⟯ K := by
  let := polynomialAlgebra k S A
  let := fractionAlgebra k[X] A K
  let := rationalAlgebra k S A K f hf
  have : IsScalarTower k[X] S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := polynomial_rational_tower k S A K f hf
  have : Algebra.EssFiniteType k[X] S := Algebra.EssFiniteType.of_isLocalization S (.powers f)
  have : Algebra.FormallyUnramified k[X] S := Algebra.FormallyUnramified.of_isLocalization (.powers f)
  have := Algebra.EssFiniteType.comp k[X] S A
  have := Algebra.FormallyUnramified.comp k[X] S A
  exact StepanovSeparableChart.generic_finite_separable k[X] A k⟮X⟯ K

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChartField
