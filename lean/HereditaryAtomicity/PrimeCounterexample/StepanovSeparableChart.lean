import Mathlib.RingTheory.Unramified.Field
import Mathlib.NumberTheory.FunctionField

/-! # Finite separable generic fields of punctured affine charts -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.StepanovSeparableChart

open Polynomial

/-- Generic fields of an essentially finite type, formally unramified chart are
finite separable over the base field of fractions. -/
theorem generic_finite_separable (R A F K : Type*) [CommRing R] [CommRing A] [Field F] [Field K]
    [Algebra R A] [Algebra R F] [Algebra R K] [Algebra A K] [Algebra F K]
    [IsScalarTower R A K] [IsScalarTower R F K] [IsFractionRing A K]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A] :
    FiniteDimensional F K ∧ Algebra.IsSeparable F K := by
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp R A K
  have := Algebra.FormallyUnramified.comp R A K
  have := Algebra.EssFiniteType.of_comp R F K
  have := Algebra.FormallyUnramified.of_restrictScalars R F K
  exact ⟨Algebra.FormallyUnramified.finite_of_free F K, Algebra.FormallyUnramified.isSeparable F K⟩

/-- The chosen coordinate t induces an action of k(t) on a generic field in
which its polynomial algebra embeds. -/
@[instance_reducible] def rationalAlgebra (k K : Type*) [Field k] [Field K] [Algebra k[X] K]
    (h : Function.Injective (algebraMap k[X] K)) : Algebra (RatFunc k) K :=
  (IsFractionRing.lift (K := RatFunc k) h).toAlgebra

/-- An unramified finite-type algebra over k[t,1/t] with domain fraction field
provides a finite separable one-variable function field over k. -/
theorem punctured_functionField (k Rₜ A K : Type*) [Field k] [CommRing Rₜ] [CommRing A] [Field K]
    [Algebra k[X] Rₜ] [IsLocalization.Away (X : k[X]) Rₜ] [Algebra Rₜ A] [Algebra k[X] A]
    [IsScalarTower k[X] Rₜ A] [Algebra A K] [Algebra k[X] K] [IsScalarTower k[X] A K]
    [IsFractionRing A K] [Algebra.EssFiniteType Rₜ A] [Algebra.FormallyUnramified Rₜ A]
    (h : Function.Injective (algebraMap k[X] A)) :
    letI := rationalAlgebra k K (show Function.Injective (algebraMap k[X] K) by
      rw [IsScalarTower.algebraMap_eq k[X] A K]
      exact (IsFractionRing.injective A K).comp h)
    FunctionField k K ∧ Algebra.IsSeparable (RatFunc k) K := by
  have hK : Function.Injective (algebraMap k[X] K) := by
    rw [IsScalarTower.algebraMap_eq k[X] A K]
    exact (IsFractionRing.injective A K).comp h
  let := rationalAlgebra k K hK
  have : IsScalarTower k[X] (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := RatFunc k) hK x).symm
  have : Algebra.EssFiniteType k[X] Rₜ := Algebra.EssFiniteType.of_isLocalization Rₜ (.powers X)
  have : Algebra.FormallyUnramified k[X] Rₜ := Algebra.FormallyUnramified.of_isLocalization (.powers X)
  have := Algebra.EssFiniteType.comp k[X] Rₜ A
  have := Algebra.FormallyUnramified.comp k[X] Rₜ A
  exact generic_finite_separable k[X] A (RatFunc k) K

end HereditaryAtomicity.PrimeCounterexample.StepanovSeparableChart
