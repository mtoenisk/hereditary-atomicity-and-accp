import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Finite étale algebras on a specialized parameter line -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart

open scoped TensorProduct

variable (U k T B : Type*) [CommRing U] [CommRing k] [CommRing T] [CommRing B]
  [Algebra U k] [Algebra U T] [Algebra U B] [Algebra T B] [IsScalarTower U T B]

/-- Base change of the given map from the parameter line to the finite chart. -/
abbrev baseAlgebra : Algebra (k ⊗[U] T) (k ⊗[U] B) :=
  (Algebra.TensorProduct.map (AlgHom.id U k) (IsScalarTower.toAlgHom U T B)).toAlgebra

theorem baseAlgebra_tower :
    letI := baseAlgebra U k T B
    IsScalarTower k (k ⊗[U] T) (k ⊗[U] B) := by
  let _ := baseAlgebra U k T B
  exact IsScalarTower.of_algebraMap_eq (R := k) (S := k ⊗[U] T) (A := k ⊗[U] B) fun a =>
    (show a ⊗ₜ[U] (1 : B) = a ⊗ₜ[U] algebraMap T B 1 by rw [map_one])

theorem baseAlgebra_tmul (a : k) (t : T) :
    letI := baseAlgebra U k T B
    algebraMap (k ⊗[U] T) (k ⊗[U] B) (a ⊗ₜ[U] t) = a ⊗ₜ[U] algebraMap T B t := rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Specializing a finite étale family preserves finiteness and étaleness over
the specialized parameter line. -/
theorem finite_etale [Module.Finite T B] [Algebra.Etale T B] :
    letI := baseAlgebra U k T B
    Module.Finite (k ⊗[U] T) (k ⊗[U] B) ∧ Algebra.Etale (k ⊗[U] T) (k ⊗[U] B) := by
  let _ := baseAlgebra U k T B
  let _ := baseAlgebra_tower U k T B
  let _ : Algebra T (k ⊗[U] B) := .compHom _ (algebraMap T B)
  have : IsScalarTower T (k ⊗[U] T) (k ⊗[U] B) :=
    .of_algebraMap_eq fun t => (baseAlgebra_tmul U k T B 1 t).symm
  have : IsScalarTower U T (k ⊗[U] B) := .of_algebraMap_eq' (by
    rw [Algebra.compHom_algebraMap_eq, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq U B])
  have : IsScalarTower U (k ⊗[U] T) (k ⊗[U] B) := .to₁₃₄ _ T _ _
  have : IsScalarTower T B (k ⊗[U] B) := .of_algebraMap_eq' rfl
  have : Algebra.IsPushout T B (k ⊗[U] T) (k ⊗[U] B) :=
    (Algebra.IsPushout.comp_iff U T k (k ⊗[U] T) (T := B)).mp inferInstance
  let _ : Algebra.IsPushout T (k ⊗[U] T) B (k ⊗[U] B) :=
    Algebra.IsPushout.symm inferInstance
  let e := Algebra.IsPushout.equiv T (k ⊗[U] T) B (k ⊗[U] B)
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart
