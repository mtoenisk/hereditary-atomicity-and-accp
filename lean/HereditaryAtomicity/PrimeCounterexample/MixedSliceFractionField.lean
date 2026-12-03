import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The generic field of a specialized affine slice

The image of the finite generic fibre in the fraction field of the affine
slice is a field. It contains the new constants and all old algebra
generators, hence contains the entire specialized ring and its fractions.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSliceFractionField

open scoped TensorProduct

variable {U T B L Q F : Type*} [CommRing U] [CommRing T] [CommRing B] [Field L]
  [Field Q] [Field F] [Algebra U B] [Algebra U L] [Algebra T B] [Algebra T Q]
  [Algebra Q F] [Algebra T F] [IsScalarTower T Q F]
  [Algebra L Q] [Algebra L F] [IsScalarTower L Q F]
  [Algebra (L ⊗[U] B) F] [IsScalarTower L (L ⊗[U] B) F]

/-- In particular Q may be the rational function field L(t). The compatibility
on T just expresses specialization of the punctured parameter line. -/
theorem surjective_sliceFractionMap [IsDomain (L ⊗[U] B)] [IsFractionRing (L ⊗[U] B) F]
    [Module.Finite T B]
    (hT : ∀ t : T, algebraMap (L ⊗[U] B) F (1 ⊗ₜ[U] (algebraMap T B t)) = algebraMap T F t) :
    ∃ π : Q ⊗[T] B →ₐ[Q] F, Function.Surjective π ∧
      ∀ b : B, π (1 ⊗ₜ[T] b) = algebraMap (L ⊗[U] B) F (1 ⊗ₜ[U] b) := by
  let inc : B →ₐ[T] F := ⟨(algebraMap (L ⊗[U] B) F).comp
    (Algebra.TensorProduct.includeRight (A := L) (B := B) (R := U)).toRingHom, hT⟩
  let π := AlgHom.liftEquiv T Q B F inc
  have right (b : B) : π (1 ⊗ₜ[T] b) = algebraMap (L ⊗[U] B) F (1 ⊗ₜ[U] b) := by
    change (1 : Q) • inc b = _
    rw [one_smul]
    rfl
  let : Module.Finite Q π.range :=
    Module.Finite.of_surjective π.rangeRestrict.toLinearMap π.rangeRestrict_surjective
  let E := Algebra.IsAlgebraic.toIntermediateField π.range
  have mem (a : L ⊗[U] B) : algebraMap (L ⊗[U] B) F a ∈ E := by
    induction a using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using E.add_mem hx hy
    | tmul c b =>
      have eq : c ⊗ₜ[U] b = algebraMap L (L ⊗[U] B) c * (1 ⊗ₜ[U] b) := by
        change _ = (c ⊗ₜ[U] (1 : B)) * _
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [eq, map_mul, ← IsScalarTower.algebraMap_apply L (L ⊗[U] B) F,
        IsScalarTower.algebraMap_apply L Q F]
      exact E.mul_mem (E.algebraMap_mem _) ⟨_,right b⟩
  refine ⟨π,fun z => ?_,right⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (L ⊗[U] B) z
  exact E.div_mem (mem a) (mem b)

end HereditaryAtomicity.PrimeCounterexample.MixedSliceFractionField
