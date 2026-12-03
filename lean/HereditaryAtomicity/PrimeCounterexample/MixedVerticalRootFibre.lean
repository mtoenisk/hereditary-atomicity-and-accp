import HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameterPushout
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricOpen
import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootBaseChange

/-! # Slope fibres of the labelled root algebra -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart

open Polynomial MixedCommonLineCritical MixedVerticalParameterPushout
open scoped Polynomial TensorProduct

variable {k L I J : Type*} [Field k] [Field L] [Algebra k L] [Fintype I] [Fintype J]
    (b : Fin 3 → L) (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

attribute [local instance] slopeAlgebra slopeAwayAlgebra slopeAwayTower

/-- The universal chart receives its three nonconstant cubic coefficients from the open. -/
abbrev chartSlopeAlgebra : Algebra (Slopes k) (MixedTaggedGeometricChart.Chart e w h slot m n) :=
  let S := MixedTaggedGeometricChart.Base e w h slot m n
  let B := MixedTaggedGeometricChart.Chart e w h slot m n
  ((algebraMap S B).comp (algebraMap (Slopes k) S)).toAlgebra

attribute [local instance] chartSlopeAlgebra
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

theorem chartSlopeAlgebra_X (j : Fin 3) :
    algebraMap (Slopes k) (MixedTaggedGeometricChart.Chart e w h slot m n) (MvPolynomial.X j) =
      algebraMap _ (MixedTaggedGeometricChart.Chart e w h slot m n)
        (algebraMap (Coeff k) (MixedTaggedGeometricChart.Base e w h slot m n) (MvPolynomial.X j.succ)) := by
  let S := MixedTaggedGeometricChart.Base e w h slot m n
  let B := MixedTaggedGeometricChart.Chart e w h slot m n
  change algebraMap S B (algebraMap (Coeff k) S (algebraMap (Slopes k) (Coeff k) (MvPolynomial.X j))) = _
  rw [slopeAlgebra_X]

/-- The structural constants act through the three-parameter polynomial ring. -/
theorem chartSlopeTower : IsScalarTower k (Slopes k) (MixedTaggedGeometricChart.Chart e w h slot m n) := by
  let S := MixedTaggedGeometricChart.Base e w h slot m n
  let B := MixedTaggedGeometricChart.Chart e w h slot m n
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply k S B, IsScalarTower.algebraMap_apply k (Coeff k) S]
  change algebraMap S B (algebraMap (Coeff k) S (algebraMap k (Coeff k) c)) =
    algebraMap S B (algebraMap (Coeff k) S ((MvPolynomial.finSuccEquiv k 3).symm (C (algebraMap k (Slopes k) c))))
  exact congrArg (fun z => algebraMap S B (algebraMap (Coeff k) S z))
    ((MvPolynomial.finSuccEquiv k 3).symm.commutes c).symm

/-- Fixing the slopes, leaving the constant coefficient variable, gives precisely
all ordered roots of the specialized polynomials on the specialized discriminant open. -/
def chartFiberEquiv [Nontrivial (Base b e w h slot m n)] (hn : 6 < n) (hs : ∀ j, slot j < n) :
    letI := slopeEvaluation (k := k) b
    L ⊗[Slopes k] (MixedTaggedGeometricChart.Chart e w h slot m n) ≃ₐ[L] Chart b e w h slot m n := by
  let := slopeEvaluation (k := k) b
  let g := MixedTaggedGeometricChart.openParameter e w h slot m n
  let U := Slopes k
  let S := MixedTaggedGeometricChart.Base e w h slot m n
  let S' := Base b e w h slot m n
  let P := MixedTaggedGeometricChart.localized e w h slot m n
  let Q := localized b e w h slot m n
  let a := MixedVerticalParameterPushout.baseEquiv b g
  let : Algebra U S' := .compHom S' (algebraMap U L)
  have : IsScalarTower U L S' := .of_algebraMap_eq fun _ => rfl
  let f : S →+* S' := a.toRingHom.comp (Algebra.TensorProduct.includeRight (R := U) (A := L) (B := S)).toRingHom
  let : Algebra S S' := f.toAlgebra
  have : IsScalarTower U S S' := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    change algebraMap L S' (algebraMap U L z) = a (1 ⊗ₜ[U] algebraMap U S z)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact (a.commutes _).symm
  have : IsScalarTower U S (MixedLabelledRootAlgebra.Chart P) := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout U L S S' := ⟨IsBaseChange.of_equiv a.toLinearEquiv fun _ => rfl⟩
  have hmap : f.comp (algebraMap (Coeff k) S) =
      (algebraMap L[X] S').comp (verticalMap (k := k) b) :=
    RingHom.ext (MixedVerticalParameterPushout.baseEquiv_tmul_one b g)
  have hdeg (i : I) : (MixedLabelledRootAlgebra.mappedFamily S' P i).natDegree = (P i).natDegree :=
    (MixedTaggedGeometricChart.localized_monic e w h slot m n hn hs i).natDegree_map _
  have hPQ : MixedLabelledRootAlgebra.mappedFamily S' P = Q := by
    funext i
    change (((MixedTaggedGeometricChart.family e w h slot m n i).map (algebraMap (Coeff k) S)).map f) =
      (((MixedTaggedGeometricChart.family e w h slot m n i).map (verticalMap (k := k) b)).map (algebraMap L[X] S'))
    simp only [map_map, hmap]
  change _ ≃ₐ[L] MixedLabelledRootAlgebra.Chart Q
  rw [← hPQ]
  exact MixedLabelledRootAlgebra.chartConstantBaseChange S' P hdeg U L

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart
