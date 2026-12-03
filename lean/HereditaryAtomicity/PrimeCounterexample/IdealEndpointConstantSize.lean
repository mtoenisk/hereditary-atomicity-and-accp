import HereditaryAtomicity.PrimeCounterexample.MixedGenericSizeBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread

/-! # Pulling marked sizes and generic separability back from the absolute chart -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedPrincipalSize MixedDivisorDegree MixedSizeBaseChange
open scoped TensorProduct nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.algebraMvPolynomial

variable {ι k l A B : Type*} [Field k] [Field l] [Algebra k l]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra l B] [IsScalarTower k l B]
    [Algebra (Seed ι k) A] [IsScalarTower k (Seed ι k) A]
    [Algebra (Seed ι l) B] [IsScalarTower l (Seed ι l) B]
    [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Module.Finite (Seed ι l) B] [FaithfulSMul (Seed ι l) B]

local notation "R₀" => Seed ι k
local notation "R₁" => Seed ι l

/-- The canonical constant tensor and polynomial coordinate square suffice
for the generic norm comparison. This applies to the projective, possibly
nonfree, affine stages of the marked example. -/
theorem constant_size_and_separability [IsIntegrallyClosed A] [IsIntegrallyClosed B]
    [Algebra.IsSeparable (FractionRing R₁) (FractionRing B)]
    (j : A →ₐ[k] B) (e : l ⊗[k] A ≃ₐ[l] B)
    (he : ∀ a : A, e (1 ⊗ₜ[k] a) = j a)
    (h : j.toRingHom.comp (algebraMap R₀ A) = (algebraMap R₁ B).comp (algebraMap R₀ R₁)) :
    Algebra.IsSeparable (FractionRing R₀) (FractionRing A) ∧
      ∀ a : A, size (ι := ι) (k := l) B (j a) = size (ι := ι) (k := k) A a := by
  let : Algebra A B := j.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (j.commutes x).symm
  let : Algebra R₀ B := .compHom B (algebraMap R₀ R₁)
  have : IsScalarTower R₀ R₁ B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R₀ A B := .of_algebraMap_eq' h.symm
  have : IsScalarTower k R₁ B := .to₁₃₄ k l R₁ B
  have : Algebra.IsPushout k l A B := ⟨IsBaseChange.of_equiv e.toLinearEquiv he⟩
  have : Algebra.IsPushout R₀ R₁ A B :=
    ((Algebra.IsPushout.comp_iff k R₀ l R₁).mp (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout k l A B))).symm
  let g := Algebra.IsPushout.equiv R₀ R₁ A B
  refine ⟨generic_separable_of_constants g,fun a => ?_⟩
  have ha : g (1 ⊗ₜ[R₀] a) = j a := by
    change (Algebra.IsPushout.equiv R₀ R₁ A B) (1 ⊗ₜ[R₀] a) = algebraMap A B a
    rw [Algebra.IsPushout.equiv_tmul,map_one,one_mul]
  exact ha ▸ size_tensor_generic g a

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
