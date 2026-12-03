import HereditaryAtomicity.PrimeCounterexample.MixedAffineTwistComponent
import HereditaryAtomicity.PrimeCounterexample.MixedDimension
import HereditaryAtomicity.AffinePerfection.BertiniParameter
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Finiteness.Descent

/-! # Geometric integrality and dimension of a finite-field twist

An affine form split by a finite Galois extension has the same geometric
coordinate algebra as the original labelled chart.  The comparison controls
all field extensions, finite type, and the actual Krull dimension of the
fixed ring over the original constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable {K E A : Type*} [Field K] [Field E] [Algebra K E] [CommRing A]
  [Algebra K A] [Algebra E A] [IsScalarTower K E A]
  [FiniteDimensional K E] [IsGalois K E] (ρ : Action K E A)
  (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]

/-- Algebraic extension of constants preserves the Krull dimension of an
affine algebra, including for the full algebraic closure. -/
theorem ringKrullDim_field_baseChange (B : Type*) [CommRing B] [Algebra K B]
    (F : Type*) [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    ringKrullDim B = ringKrullDim (F ⊗[K] B) := by
  have h := ringKrullDim_eq_of_integral_injective (algebraMap B (B ⊗[K] F))
    (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K F).injective)
    (algebraMap_isIntegral_iff.mpr inferInstance)
  exact h.trans (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K B F).toRingEquiv)

/-- Geometric integrality can be checked after one algebraically closed
algebraic extension of constants. -/
theorem isDomain_field_baseChange (B : Type*) [CommRing B] [Algebra K B]
    (C : Type*) [Field C] [Algebra K C] [IsAlgClosed C] [Algebra.IsAlgebraic K C]
    [IsDomain (C ⊗[K] B)] (F : Type*) [Field F] [Algebra K F] : IsDomain (F ⊗[K] B) := by
  let T := AlgebraicClosure F
  let j : C →ₐ[K] T := IsAlgClosed.lift
  let : Algebra C T := j.toRingHom.toAlgebra
  have : IsScalarTower K C T := .of_algebraMap_eq fun x => (j.commutes x).symm
  have : IsDomain (T ⊗[C] (C ⊗[K] B)) :=
    AffinePerfection.isDomain_tensorProduct_of_isAlgClosed T (C ⊗[K] B)
  have : IsDomain (T ⊗[K] B) :=
    (Algebra.TensorProduct.cancelBaseChange K C T T B).symm.injective.isDomain _
  let u : F ⊗[K] B →ₐ[K] T ⊗[K] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K F T) (AlgHom.id K B)
  have hu : Function.Injective u :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (IsScalarTower.toAlgHom K F T).toLinearMap (algebraMap F T).injective
  exact hu.isDomain u

/-- Finite type descends from any geometric presentation of the fixed twist. -/
theorem fixed_finiteType [Algebra.FiniteType Ω (Ω ⊗[E] A)] :
    Algebra.FiniteType K (fixed ρ) := by
  let e := furtherBaseChangeEquiv ρ Ω
  have : Algebra.FiniteType Ω (Ω ⊗[K] fixed ρ) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat Ω

/-- The actual fixed algebra has the dimension of the chart over algebraic
splitting constants. -/
theorem ringKrullDim_fixed [Algebra.IsAlgebraic K Ω] :
    ringKrullDim (fixed ρ) = ringKrullDim (Ω ⊗[E] A) :=
  (ringKrullDim_field_baseChange (K := K) (fixed ρ) Ω).trans
    (ringKrullDim_eq_of_ringEquiv (furtherBaseChangeEquiv ρ Ω).toRingEquiv)

/-- A geometrically integral split chart gives an integral twist over every
extension of the original field. -/
theorem fixed_isDomain_baseChange [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    [IsDomain (Ω ⊗[E] A)] (F : Type*) [Field F] [Algebra K F] : IsDomain (F ⊗[K] fixed ρ) := by
  have : IsDomain (Ω ⊗[K] fixed ρ) := (furtherBaseChangeEquiv ρ Ω).injective.isDomain _
  exact isDomain_field_baseChange (fixed ρ) Ω F

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
