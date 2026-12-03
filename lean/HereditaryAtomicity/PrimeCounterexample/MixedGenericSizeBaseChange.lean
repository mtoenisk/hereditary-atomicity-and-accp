import HereditaryAtomicity.PrimeCounterexample.MixedSizeBaseChange
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Unramified.Field

/-! # Constant extension of the normalized degree via the generic fibre

For a finite domain over a polynomial seed, the generic fibre is its
fraction field. The field norm and the field degree commute with extension
of seed constants whenever the extended affine model is a domain.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSizeBaseChange

open MixedDivisorDegree MixedPrincipalSize
open scoped TensorProduct nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {ι k l A C : Type*} [Field k] [Field l] [Algebra k l]
    [CommRing A] [IsDomain A] [CommRing C] [IsDomain C]
local notation "S" => Seed ι k
local notation "T" => Seed ι l
local notation "K" => FractionRing S
local notation "F" => FractionRing T
local notation "E" => FractionRing A
local notation "L" => FractionRing C

variable [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι l) C] [Module.Finite (Seed ι l) C] [FaithfulSMul (Seed ι l) C]

local instance genericFractionAlgebra {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra R B] [FaithfulSMul R B] : Algebra (FractionRing R) (FractionRing B) :=
  FractionRing.liftAlgebra R (FractionRing B)

variable (e : Seed ι l ⊗[Seed ι k] A ≃ₐ[Seed ι l] C)

/-- The generic fibre of the same tensor model, fixing all old functions. -/
def genericTensorModel : F ⊗[K] E ≃ₐ[F] L :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (Algebra.IsPushout.equiv S K A E).symm).trans
    ((Algebra.TensorProduct.cancelBaseChange S K F F A).trans
      ((Algebra.TensorProduct.cancelBaseChange S T F F A).symm.trans
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) e).trans (Algebra.IsPushout.equiv T F C L))))

theorem genericTensorModel_old (a : A) :
    genericTensorModel e (1 ⊗ₜ[K] algebraMap A E a) =
      algebraMap C L (e (1 ⊗ₜ[S] a)) := by
  simp [genericTensorModel, Algebra.IsPushout.equiv_symm_algebraMap_right, Algebra.IsPushout.equiv_tmul]

private theorem faithfullyFlatField (P Q : Type*) [Field P] [Field Q] [Algebra P Q] :
    Module.FaithfullyFlat P Q :=
  Module.FaithfullyFlat.of_linearEquiv _ _ (Module.Free.chooseBasis P Q).repr

include e in
/-- Separability of the geometric generic fibre descends to the smaller
field by faithfully flat descent of formal unramifiedness. -/
theorem generic_separable_of_constants [Algebra.IsSeparable F L] : Algebra.IsSeparable K E := by
  let : FiniteDimensional K E := .of_isLocalization S A S⁰
  let : Algebra.FormallyUnramified F L := .of_isSeparable F L
  let : Algebra.FormallyUnramified F (F ⊗[K] E) := .of_equiv (genericTensorModel e).symm
  let : Module.FaithfullyFlat K F := faithfullyFlatField K F
  let : Algebra.FormallyUnramified K E := .of_formallyUnramified_tensorProduct_of_faithfullyFlat F
  exact Algebra.FormallyUnramified.isSeparable K E

variable [IsIntegrallyClosed A] [IsIntegrallyClosed C]

/-- The multiplication determinant is taken only over the generic fields,
so the finite affine modules need no free bases. -/
theorem size_tensor_generic (a : A) :
    size (ι := ι) (k := l) C (e (1 ⊗ₜ[S] a)) = size (ι := ι) (k := k) A a := by
  let : FiniteDimensional K E := .of_isLocalization S A S⁰
  let : FiniteDimensional F L := .of_isLocalization T C T⁰
  have rank : Module.finrank F L = Module.finrank K E := by
    rw [← (genericTensorModel e).toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  have normEq : Algebra.intNorm T C (e (1 ⊗ₜ[S] a)) = algebraMap S T (Algebra.intNorm S A a) := by
    apply IsFractionRing.injective T F
    rw [Algebra.algebraMap_intNorm_fractionRing, ← genericTensorModel_old e,
      Algebra.norm_eq_of_algEquiv, norm_tensor, ← Algebra.algebraMap_intNorm_fractionRing,
      ← IsScalarTower.algebraMap_apply S K F, ← IsScalarTower.algebraMap_apply S T F]
  unfold size
  rw [rank,normEq,MvPolynomial.algebraMap_def]
  simp only [MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective _ (algebraMap k l).injective]

end HereditaryAtomicity.PrimeCounterexample.MixedSizeBaseChange
