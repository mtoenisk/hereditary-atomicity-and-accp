import HereditaryAtomicity.PrimeCounterexample.MixedGeometricData
import HereditaryAtomicity.PrimeCounterexample.MixedNormality

/-! # Arithmetic regularity certified by the tensor model of the same stage -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped TensorProduct
variable {p i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} (Z : State p S i)

@[instance_reducible] def State.ambientAlgebra : Algebra Z.k U :=
  ((algebraMap (ConstantClosure p) U).comp Z.k.val.toRingHom).toAlgebra

@[instance_reducible] def State.coefficientAlgebra : Algebra Z.k Z.A := (oldConstant Z).toAlgebra

theorem State.ambientTower :
    @IsScalarTower Z.k (ConstantClosure p) U (inferInstance : Algebra Z.k (ConstantClosure p)).toSMul
      (inferInstance : Algebra (ConstantClosure p) U).toSMul Z.ambientAlgebra.toSMul := by
  let := Z.ambientAlgebra
  exact IsScalarTower.of_algebraMap_eq (R := Z.k) (S := ConstantClosure p) (A := U) fun _ => rfl

theorem State.coefficientTower :
    @IsScalarTower Z.k Z.A U Z.coefficientAlgebra.toSMul (inferInstance : Algebra Z.A U).toSMul
      Z.ambientAlgebra.toSMul := by
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  exact IsScalarTower.of_algebraMap_eq (R := Z.k) (S := Z.A) (A := U) fun _ => rfl

def State.geometricallyIntegral : Prop :=
  letI := Z.coefficientAlgebra
  IsDomain ((ConstantClosure p) ⊗[Z.k] Z.A)

/-- Geometric normality descends to this arithmetic ring along its
faithfully flat extension of constants. -/
theorem State.normal_of_geometric (tensor : Z.geometricallyIntegral)
    (normal : IsIntegrallyClosed (MixedCommonImage.Stage (ConstantClosure p) Z.A)) :
    IsIntegrallyClosed Z.A := by
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  have : IsDomain ((ConstantClosure p) ⊗[Z.k] Z.A) := tensor
  let := normal
  have : Algebra.IsIntegral Z.k (ConstantClosure p) := Algebra.IsIntegral.tower_top (ZMod p)
  let E := MixedCommonImage.stageEquiv (ConstantClosure p) Z.k Z.A
  let c := Algebra.TensorProduct.comm Z.k Z.A (ConstantClosure p)
  have : IsDomain (Z.A ⊗[Z.k] (ConstantClosure p)) := (c.toRingEquiv.trans E.toRingEquiv).injective.isDomain _
  have : IsIntegrallyClosed (Z.A ⊗[Z.k] (ConstantClosure p)) :=
    IsIntegrallyClosed.of_equiv (R := MixedCommonImage.Stage (ConstantClosure p) Z.A)
      (c.toRingEquiv.trans E.toRingEquiv).symm
  exact (MixedNormality.normalDomain_of_faithfullyFlat Z.A (Z.A ⊗[Z.k] (ConstantClosure p))).2

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
