import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorPhysical
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryBatch

/-! # Size and old-field descent through a finite batch of firings -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
local notation "k" => ZMod p

/-- Each firing has its own arithmetic norm formula. Propagating the
boundary through the path gives the same ambient size for every test. -/
theorem BatchPath.rawGap {i : ℕ} {base S T : PhysicalStage p C Ω} {e b : RawRequest i → base.raw}
    {cut : PhysicalStage p C Ω → ℕ} {rows : List (RawRequest i)}
    (path : BatchPath base e b cut S T rows) (hS : S.ArithmeticBoundary) :
    RawGap S.order T.order (completeSize k) := by
  induction path with
  | nil => exact RawGap.refl _ _
  | idle _ _ ih => exact ih hS
  | fire step _ ih =>
    have hM := step.arithmeticBoundary hS
    exact (PhysicalStage.rawGap_of_boundary step.extension.raw hM step.contraction step.small).trans (ih hM)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
