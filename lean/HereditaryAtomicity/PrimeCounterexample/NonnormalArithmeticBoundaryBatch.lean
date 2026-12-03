import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPhysical
import HereditaryAtomicity.PrimeCounterexample.NonnormalBatchRows

/-! # Arithmetic boundary across the inserted covers in one finite batch -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial RatFunc IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

variable {S T : PhysicalStage p C Ω}

/-- Each inserted common-divisor cover carries its own arithmetic boundary. -/
theorem ServedAt.arithmeticBoundary {i : ℕ} {r : RawRequest i} {e b : Ω} {n : ℕ}
    (step : ServedAt r e b n S T) (h : S.ArithmeticBoundary) : T.ArithmeticBoundary :=
  PhysicalStage.ArithmeticBoundary.separableStep h step.extension.arithmetic step.root step.arithmetic
    step.arithmetic_sep step.arithmeticDegree step.scale step.val

/-- The boundary survives all the firings that follow the ordinary step. -/
theorem BatchPath.arithmeticBoundary {i : ℕ} {U : PhysicalStage p C Ω} {e b : RawRequest i → U.raw}
    {cut : PhysicalStage p C Ω → ℕ} {rows : List (RawRequest i)}
    (path : BatchPath U e b cut S T rows) (h : S.ArithmeticBoundary) : T.ArithmeticBoundary := by
  induction path with
  | nil => exact h
  | idle _ _ ih => exact ih h
  | fire step _ ih => exact ih (step.arithmeticBoundary h)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
