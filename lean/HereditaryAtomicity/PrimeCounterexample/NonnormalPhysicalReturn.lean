import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorRegistered
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSeparation
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturnPole
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturnBlocks

/-! # Elementwise Frobenius return on the one physical union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial CharTwoCounterexample StageUnion InterleavedBlockReturn
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]
local notation "k" => ZMod p

variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A
local notation "L" => interleavedUnionLength A (completeOrders_integral S H steps)

/-- An arbitrary strict-chain subring contains a Frobenius power of every
member of this union. Both the projection and the point comparison use
the same ordered family of the run's ordinary ratios. -/
theorem returns_in_strict_subring (initial : (S 0).ArithmeticBoundary)
    (signed : ∀ f : D, f≠0 → ∃ c, ∀ j ≥ c, ∀ fj : (S j).order, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio)
    (T : Subring Ω) (sub : T≤(D).toSubring) (bad : ¬WfDvdMonoid T) (x : D) :
    ∃ n : ℕ, (x:Ω)^(p^n) ∈ T := by
  exact ambient_return_of_stage_poles A (completeOrders_integral S H steps)
    (fun j => (all_boundaries H steps initial j).orderPoleData) L (unionRatio H steps)
    (integral_of_zero_size H steps initial) (ratio_nonzero_positive H steps initial)
    (fun f hf _ => small_blocks_of_registered_scalar H steps initial f hf (signed f hf))
    (fun b sorted => ordered_blocks_separate H steps b sorted) T sub bad x

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun
