import HereditaryAtomicity.PrimeCounterexample.MixedTaggedVerticalFiber
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalIntegralChart
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeModels
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistDimension

/-! # Geometric integrality of the generic vertical fibre and its good slope open -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity
open MixedVerticalParameters MixedCommonLineBaseChange
open scoped TensorProduct

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)
  [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
  [@IsScalarTower K E D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra E D.ParameterRing).toSMul kparam.toSMul]
  [Nontrivial D.ParameterRing] [kchart : Algebra K D.SheetRing]
  [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
  [echart : Algebra E D.SheetRing]
  [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
  [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]
  (v : ∀ i, Coset (d i) (r i)) (period : nextNumber r d v ^ Module.finrank K E = 1)

/-- The generic vertical fibre of a fixed arithmetic twist remains integral over every
extension of the three-slope function field. The conclusion concerns the cubic's
actual slope coordinates in the descended ring. -/
theorem generic_vertical_integral (htags : Function.Injective D.h) (hslot : Function.Injective D.slot)
    (hm : 0 < D.m) (hs : ∀ j, 6 < D.slot j)
    (F Ω : Type*) [Field F] [Algebra (MvPolynomial (Fin 3) K) F] [IsFractionRing (MvPolynomial (Fin 3) K) F]
    [Field Ω] [Algebra F Ω] [Algebra (MvPolynomial (Fin 3) K) Ω] [IsScalarTower (MvPolynomial (Fin 3) K) F Ω] :
    letI := ((D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)).toRingHom.toAlgebra
    IsDomain (Ω ⊗[MvPolynomial (Fin 3) K] D.Twist v period) := by
  let k := AlgebraicClosure E
  let C := ClosedConstants k
  let b := slopes (L := C) k
  let φ := algebraMap E k
  let e := φ ∘ D.e
  let w := φ ∘ D.w
  let h i j := φ (D.h i j)
  let U := MvPolynomial (Fin 3) K
  let q := (D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)
  let : Algebra U (D.Twist v period) := q.toRingHom.toAlgebra
  let : Algebra K C := .compHom C (algebraMap K k)
  have : IsScalarTower K k C := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (DirectionField k)
  have hb : AlgebraicIndependent k b := slopes_independent k
  have htag : Function.Injective h := by
    intro i j hh
    exact htags (funext fun t => φ.injective (congrFun hh t))
  have hres := MixedVerticalGeometricChart.openParameter_ne_zero b e w h D.slot D.m D.n hb
    htag hslot hm D.large fun j => ⟨hs j, D.slots j⟩
  have : IsDomain (MixedVerticalGeometricChart.Base b e w h D.slot D.m D.n) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors hres)
  have : IsDomain (MixedVerticalGeometricChart.Chart b e w h D.slot D.m D.n) :=
    MixedVerticalGeometricChart.chart_isDomain e w h htag D.slot hslot hm D.large fun j => ⟨hs j, D.slots j⟩
  let : Algebra U C := MixedVerticalParameterPushout.slopeEvaluation (k := K) b
  refine MixedVerticalSpread.generic_domain_of_independent_slopes b (hb.restrictScalars (algebraMap K k).injective) ?_ F Ω
  exact (D.verticalFiberEquiv v period k C b).injective.isDomain _

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

/-- All field-valued slopes outside a single proper closed subset have integral
vertical fibres, including after every extension of the residue field. -/
theorem exists_principalOpen_vertical_integral (htags : Function.Injective D.h)
    (hslot : Function.Injective D.slot) (hm : 0 < D.m) (hs : ∀ j, 6 < D.slot j) :
    let U := MvPolynomial (Fin 3) K
    letI := ((D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)).toRingHom.toAlgebra
    ∃ a : U, a ≠ 0 ∧ ∀ {M : Type*} [Field M] [Algebra U M], algebraMap U M a ≠ 0 →
      IsDomain (M ⊗[U] D.Twist v period) := by
  let U := MvPolynomial (Fin 3) K
  let F := FractionRing U
  let Ω := AlgebraicClosure F
  let B := D.Twist v period
  let q := (D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)
  let : Algebra U B := q.toRingHom.toAlgebra
  have : IsScalarTower K U B := .of_algebraMap_eq fun x => (q.commutes x).symm
  have : Algebra.FiniteType K B := D.twist_finiteType v period
  have : Algebra.FiniteType U B := Algebra.FiniteType.of_restrictScalars_finiteType K U B
  let : Algebra U Ω := .compHom Ω (algebraMap U F)
  have : IsScalarTower U F Ω := .of_algebraMap_eq fun _ => rfl
  have : IsDomain (Ω ⊗[U] B) := D.generic_vertical_integral v period htags hslot hm hs F Ω
  have : IsDomain (Ω ⊗[F] (F ⊗[U] B)) := (Algebra.TensorProduct.cancelBaseChange U F Ω Ω B).injective.isDomain _
  exact MixedSlopeSpread.exists_principal_open (R := U) (F := F) (Ω := Ω) (B := B)

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
