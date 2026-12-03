import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalScalar
import HereditaryAtomicity.PrimeCounterexample.InterleavedRegisteredTail
import HereditaryAtomicity.PrimeCounterexample.InterleavedChronologicalChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorRegistered

/-! # The eventual signed divisor test on every registered chronological run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p] [PerfectRing Ω p]
local notation "k" => ZMod p
variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (S i) i)
    (steps : ∀ i,ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))

private local instance scheduledConstants (i : ℕ) : Fintype (steps i).constants := (steps i).finite

/-- Registration and the chosen seed data discharge scalar descent for
every dividend on one and the same scheduled tower. -/
theorem PhysicalRun.seeded_scalar (code : Ω ↪ ℕ)
    (cut : ∀ i,registeredOrdinaryCut code i (steps i).before≤(steps i).protectedChoice.round)
    (initial : (S 0).ArithmeticBoundary) (moving : (S 0).HasMovingChart)
    (f : ring (completeOrders S H steps)) (hf : f≠0) :
    ∃ c, ∀ j ≥ c, ∀ fj : (S j).order, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio := by
  have hseed := PhysicalRun.initial_seed_size H initial
  have bound := PhysicalRun.seven_lt_endpoint H steps hseed
  have fields := PhysicalRun.movingCharts H steps moving
  have boundary (i : ℕ) : (S i).ArithmeticBoundary := by
    induction i with
    | zero => exact initial
    | succ i ih => exact ((steps i).arithmeticBoundaries ih).2.2
  apply PhysicalRun.eventually_registered_scalar H steps code _ f hf
  intro j a b nz bn deg dvd reg
  exact (steps j).registered_scalar code (cut j) ((steps j).hasMovingCharts (fields j)).1
    ((steps j).arithmeticBoundaries (boundary j)).2.1
    (lt_trans (by norm_num : (0:ℚ)<7) (bound j))
    (le_trans (by norm_num : (1:ℚ)≤7) (bound (j+1)).le) a nz bn deg dvd reg

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
