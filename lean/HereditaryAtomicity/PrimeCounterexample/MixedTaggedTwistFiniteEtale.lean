import HereditaryAtomicity.PrimeCounterexample.MixedAffineFiniteEtaleDescent
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart

/-! # The arithmetic tagged twist is finite étale over the descended parameter open -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedAffineDescent MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)
  [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
  [eparam : Algebra E D.ParameterRing]
  [@IsScalarTower E (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul eparam.toSMul]
  [paramTower : @IsScalarTower K E D.ParameterRing Algebra.toSMul eparam.toSMul kparam.toSMul]

/-- The coefficient Frobenius action on the affine parameter open. -/
def parameterAction : Action K E D.ParameterRing :=
  cyclicAction D.parameterFrobenius D.parameterFrobenius_period fun t => by
    rw [IsScalarTower.algebraMap_apply E (Coeff E) D.ParameterRing,
      IsScalarTower.algebraMap_apply E (Coeff E) D.ParameterRing]
    exact baseEquiv_C D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next t

variable [Nontrivial D.ParameterRing] (v : ∀ i, Coset (d i) (r i))
    [kchart : Algebra K D.SheetRing]
    [ktower : @IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    (period : nextNumber r d v ^ Module.finrank K E = 1)
    [echart : Algebra E D.SheetRing]
    [etower : @IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
    [sheetTower : @IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

omit paramTower sheetTower in
/-- The structural map of the tagged chart intertwines the full Galois actions. -/
theorem structural_equivariance (σ : E ≃ₐ[K] E) (a : D.ParameterRing) :
    (D.action v period).act σ (algebraMap D.ParameterRing D.SheetRing a) =
      algebraMap D.ParameterRing D.SheetRing (D.parameterAction.act σ a) := by
  let Fr := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ
  change Fr ^ j.val = σ at hj
  rw [← hj, map_pow, map_pow]
  change (deckRepresentation K E (D.sheetFrobenius v period) (D.sheetFrobenius_period v period) Fr ^ j.val)
    (algebraMap D.ParameterRing D.SheetRing a) = algebraMap D.ParameterRing D.SheetRing
      ((deckRepresentation K E D.parameterFrobenius D.parameterFrobenius_period Fr ^ j.val) a)
  rw [deckRepresentation_frobenius, deckRepresentation_frobenius, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
  exact (Function.Semiconj.iterate_right (fun x => (D.sheetFrobenius_base v period x).symm)
    j.val a).symm

/-- The descended algebra of sheet frames is finite étale over the fixed parameter open. -/
theorem twist_finite_etale :
    letI := fixedAlgebra D.parameterAction (D.action v period) (D.structural_equivariance v period)
    Module.Finite (fixed D.parameterAction) (D.Twist v period) ∧
      Algebra.Etale (fixed D.parameterAction) (D.Twist v period) := by
  let hm := localized_monic D.e D.w D.h D.slot D.m D.n D.large D.slots
  let hs := localized_separable D.e D.w D.h D.slot D.m D.n D.large D.slots
  have : Module.Finite D.ParameterRing D.SheetRing := MixedLabelledRootAlgebra.chart_finite _ hm hs
  have : Algebra.Etale D.ParameterRing D.SheetRing := MixedLabelledRootAlgebra.chart_etale _ hm hs
  exact fixed_finite_etale D.parameterAction (D.action v period) (D.structural_equivariance v period)

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
