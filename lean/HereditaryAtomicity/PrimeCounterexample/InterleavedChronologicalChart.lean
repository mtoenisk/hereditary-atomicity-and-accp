import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryRounds

/-! # Propagation of separating charts through each selected round and firing -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
variable {S T : PhysicalStage p C Ω}

theorem BatchPath.hasMovingChart {i : ℕ} {U : PhysicalStage p C Ω} {e b : RawRequest i → U.raw}
    {cut : PhysicalStage p C Ω → ℕ} {rows : List (RawRequest i)}
    (path : BatchPath U e b cut S T rows) (h : S.HasMovingChart) : T.HasMovingChart := by
  induction path with
  | nil => exact h
  | idle _ _ ih => exact ih h
  | fire step _ ih => exact ih (h.separable step.extension.arithmetic step.root step.arithmetic
      step.arithmetic_sep step.arithmeticDegree step.val)

variable [CharP Ω p] [PerfectRing Ω p] {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}

theorem ChronologicalRound.hasMovingCharts (s : ChronologicalRound i S T H H')
    (h : S.HasMovingChart) : s.before.HasMovingChart ∧ s.ordinary.HasMovingChart ∧ T.HasMovingChart := by
  have hp := h.pure _ s.pure.arithmetic s.pure.ramification
  have ho := hp.separable s.ordinaryInclusion.arithmetic ((s.y:s.ordinary.fields.arithmetic):Ω)
    s.arithmetic_field s.arithmetic_separable s.arithmetic_degree s.ordinary_ramification
  exact ⟨hp,ho,s.path.hasMovingChart ho⟩

theorem PhysicalRun.movingCharts {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (step : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))
    (seed : (stage 0).HasMovingChart) : ∀ i,(stage i).HasMovingChart := by
  intro i
  induction i with
  | zero => exact seed
  | succ i ih => exact ((step i).hasMovingCharts ih).2.2

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
