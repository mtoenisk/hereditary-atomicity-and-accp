import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorBatch
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryRounds
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalFraction

/-! # Bounded small divisors on the chronological raw tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [CharP Ω p]
local notation "k" => ZMod p

variable {S T : PhysicalStage p C Ω} {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}

/-- A single chronological round consumes just the scalar calculation on
the raw signed chart. Smallness and divisibility on both sides of that
chart follow from the chosen pure step and finite firing path. -/
theorem ChronologicalRound.complete_scalar
    (s : ChronologicalRound i S T H H') (boundary : S.ArithmeticBoundary) (f : S.order) (nz : f≠0)
    (ordinary : RawOrdinaryScalar s.ordinaryInclusion.raw (completeSize k)
      (Subalgebra.inclusion s.pure.inclusion f) s.ordinaryRatio) :
    RawOrdinaryScalar s.output_le (completeSize k) f s.outputRatio := by
  obtain ⟨hp,ho,_⟩ := s.arithmeticBoundaries boundary
  have pure := PhysicalStage.rawGap_of_boundary s.pure.inclusion hp s.pure.contraction s.pure.small
  have batch := s.path.rawGap ho
  let : Module.Finite k[X] s.ordinary.order := s.ordinary.order_finite
  exact complete_round_scalar pure s.ordinaryInclusion.raw batch f nz s.ordinaryRatio
    (completeSize_mono s.ordinary.order) ordinary

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
