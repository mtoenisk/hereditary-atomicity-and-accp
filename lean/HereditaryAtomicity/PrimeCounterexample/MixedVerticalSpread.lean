import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Geometric slope fibres after splitting a form of an affine algebra -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread

open scoped TensorProduct

set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 6000

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {k l A B : Type*} [Field k] [Field l] [Algebra k l] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra l B] [IsScalarTower k l B]

/-- The map from the arithmetic form to its presentation over the splitting constants. -/
def formMap (e : l ⊗[k] A ≃ₐ[l] B) : A →ₐ[k] B :=
  (e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight

variable {ι : Type*}

/-- If an isomorphism after splitting the constants respects the slope coordinates,
then taking the fibre over any slope point with values in the splitting field or
an extension commutes with the isomorphism. -/
def fiberEquiv {Ω : Type*} [Field Ω]
    [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    [Algebra (MvPolynomial ι l) B] [IsScalarTower l (MvPolynomial ι l) B]
    [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι l) Ω]
    [IsScalarTower (MvPolynomial ι k) (MvPolynomial ι l) Ω]
    (e : l ⊗[k] A ≃ₐ[l] B)
    (h : (formMap e).toRingHom.comp (algebraMap (MvPolynomial ι k) A) =
      (algebraMap (MvPolynomial ι l) B).comp (algebraMap (MvPolynomial ι k) (MvPolynomial ι l))) :
    Ω ⊗[MvPolynomial ι k] A ≃ₐ[Ω] Ω ⊗[MvPolynomial ι l] B := by
  let U := MvPolynomial ι k
  let V := MvPolynomial ι l
  let u := formMap e
  let : Algebra A B := u.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (u.commutes x).symm
  let : Algebra U B := .compHom B (algebraMap U V)
  have : IsScalarTower U V B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower U A B := .of_algebraMap_eq' h.symm
  have : IsScalarTower k V B := .to₁₃₄ k l V B
  have : Algebra.IsPushout k l A B := ⟨IsBaseChange.of_equiv e.toLinearEquiv fun _ => rfl⟩
  have : Algebra.IsPushout U V A B :=
    ((Algebra.IsPushout.comp_iff k U l V).mp (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout k l A B))).symm
  exact (Algebra.TensorProduct.cancelBaseChange U V Ω Ω A).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (Algebra.IsPushout.equiv U V A B))

/-- A morphism of slope-coordinate algebras is determined by its values on the
coordinates, since its action on constants is fixed by the scalar towers. -/
theorem formMap_comp_of_variables
    [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    [Algebra (MvPolynomial ι l) B] [IsScalarTower l (MvPolynomial ι l) B]
    (e : l ⊗[k] A ≃ₐ[l] B)
    (hx : ∀ i, formMap e (algebraMap (MvPolynomial ι k) A (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι l) B (MvPolynomial.X i)) :
    (formMap e).toRingHom.comp (algebraMap (MvPolynomial ι k) A) =
      (algebraMap (MvPolynomial ι l) B).comp (algebraMap (MvPolynomial ι k) (MvPolynomial ι l)) := by
  let U := MvPolynomial ι k
  let V := MvPolynomial ι l
  have : IsScalarTower k V B := .to₁₃₄ k l V B
  apply MvPolynomial.ringHom_ext
  · intro c
    change formMap e (algebraMap U A (algebraMap k U c)) = algebraMap V B (algebraMap U V (algebraMap k U c))
    rw [← IsScalarTower.algebraMap_apply k U A, (formMap e).commutes,
      ← IsScalarTower.algebraMap_apply k U V, ← IsScalarTower.algebraMap_apply k V B]
  · intro i
    change formMap e (algebraMap U A (MvPolynomial.X i)) = algebraMap V B (MvPolynomial.map (algebraMap k l) (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    exact hx i

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread
