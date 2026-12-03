import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart

/-! # Constant algebras on the parameter open and the simultaneous root chart -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)

/-- The canonical scalar action on the localization comes through its polynomial coefficients. -/
theorem parameterCoefficientTower (F : Type*) [Field F] [Algebra F E] :
    @IsScalarTower F (Coeff E) D.ParameterRing Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The constant maps from the rational and splitting fields commute on the parameter open. -/
theorem parameterConstantTower :
    @IsScalarTower K E D.ParameterRing Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The scalar map on the simultaneous root chart factors through its parameter ring. -/
abbrev sheetAlgebra (F : Type*) [Field F] [Algebra F E] : Algebra F D.SheetRing :=
  ((algebraMap D.ParameterRing D.SheetRing).comp (algebraMap F D.ParameterRing)).toAlgebra

theorem sheetParameterTower (F : Type*) [Field F] [Algebra F E] :
    letI := D.sheetAlgebra F
    @IsScalarTower F D.ParameterRing D.SheetRing Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
  let := D.sheetAlgebra F
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem sheetConstantTower :
    letI := D.sheetAlgebra K
    letI := D.sheetAlgebra E
    @IsScalarTower K E D.SheetRing Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
  let := D.sheetAlgebra K
  let := D.sheetAlgebra E
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
