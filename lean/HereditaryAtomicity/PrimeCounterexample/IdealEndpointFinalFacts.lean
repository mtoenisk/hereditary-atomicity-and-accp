import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantSize
import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants
import Mathlib.RingTheory.Finiteness.Descent

/-! # Finite normal models and size-zero constants below the absolute chart -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedPrincipalSize MixedDivisorDegree
open scoped TensorProduct
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.algebraMvPolynomial

variable {ι k l A B : Type*} [Field k] [Field l] [Algebra k l] [IsAlgClosed l]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra l B] [IsScalarTower k l B]
    [Algebra (Seed ι k) A] [IsScalarTower k (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι l) B] [IsScalarTower l (Seed ι l) B] [FaithfulSMul (Seed ι l) B]
    [Module.Finite (Seed ι l) B] [IsIntegrallyClosed B]
local notation "R₀" => Seed ι k
local notation "R₁" => Seed ι l

/-- All affine finiteness and normality hypotheses in the norm comparison
descend from the geometric model. No separate boundary analysis over the
final field is required to recognize the size-zero coefficients. -/
theorem final_model_facts [Nonempty ι] [Algebra.IsIntegral k l]
    [Algebra.IsSeparable (FractionRing R₁) (FractionRing B)]
    (j : A →ₐ[k] B) (hj : Function.Injective j) (e : l ⊗[k] A ≃ₐ[l] B)
    (he : ∀ a : A, e (1 ⊗ₜ[k] a) = j a)
    (comm : j.toRingHom.comp (algebraMap R₀ A) = (algebraMap R₁ B).comp (algebraMap R₀ R₁))
    (Q : BoundaryFibre (ι := ι) (k := l) B) (unique : ∀ q, q=Q) :
    ∃ (normal : IsIntegrallyClosed A) (finite : Module.Finite R₀ A),
      letI := normal
      letI := finite
      Algebra.IsSeparable (FractionRing R₀) (FractionRing A) ∧
      (∀ a : A, size (ι := ι) (k := l) B (j a) = size (ι := ι) (k := k) A a) ∧
      ∀ a : A, a ≠ 0 → size (ι := ι) (k := k) A a = 0 → a ∈ (algebraMap k A).range := by
  let : Algebra A B := j.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (j.commutes x).symm
  let : Algebra R₀ B := .compHom B (algebraMap R₀ R₁)
  have : IsScalarTower R₀ R₁ B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R₀ A B := .of_algebraMap_eq' comm.symm
  have : IsScalarTower k R₁ B := .to₁₃₄ k l R₁ B
  have : Algebra.IsPushout k l A B := ⟨IsBaseChange.of_equiv e.toLinearEquiv he⟩
  have : Algebra.IsPushout R₀ R₁ A B :=
    ((Algebra.IsPushout.comp_iff k R₀ l R₁).mp (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout k l A B))).symm
  let e₀ := Algebra.IsPushout.equiv k R₀ l R₁
  let : Module.Free R₀ (R₀ ⊗[k] l) := Module.Free.of_basis ((Module.Free.chooseBasis k l).baseChange R₀)
  let : Module.Free R₀ R₁ := Module.Free.of_equiv e₀.toLinearEquiv
  let : Module.FaithfullyFlat R₀ R₁ := .of_linearEquiv _ _ (Module.Free.chooseBasis R₀ R₁).repr
  let e' := Algebra.IsPushout.equiv R₀ R₁ A B
  let : Module.Finite R₁ (R₁ ⊗[R₀] A) := Module.Finite.equiv e'.symm.toLinearEquiv
  let : Module.Finite R₀ A := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat R₁
  let : IsDomain (l ⊗[k] A) := e.injective.isDomain _
  let c := Algebra.TensorProduct.comm k A l
  have : IsDomain (A ⊗[k] l) := c.injective.isDomain _
  have : IsIntegrallyClosed (A ⊗[k] l) := IsIntegrallyClosed.of_equiv (c.toRingEquiv.trans e.toRingEquiv).symm
  let : IsIntegrallyClosed A := (MixedNormality.normalDomain_of_faithfullyFlat A (A ⊗[k] l)).2
  obtain ⟨sep,sizeEq⟩ := constant_size_and_separability j e he comm
  refine ⟨inferInstance,inferInstance,sep,sizeEq,fun a ha hsize => ?_⟩
  have alg := MixedSizeConstants.isAlgebraic_of_size_zero B Q unique (j a)
    ((map_ne_zero_iff j hj).mpr ha) ((sizeEq a).trans hsize)
  exact MixedEmbeddedStage.full_constants_of_geometricDomain (L := l) a
    ((isIntegral_algHom_iff j hj).mp (isIntegral_trans (j a) alg.isIntegral))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
