import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorRound

/-! # Small blocks on the single union of all chronological round outputs -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]
local notation "k" => ZMod p

variable (S : ℕ → PhysicalStage p C Ω) (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] in
theorem completeOrders_integral (i : ℕ) : Algebra.IsIntegral (ZMod p)[X] (completeOrders S H steps i) := by
  let : Module.Finite k[X] ((S i).order) := (S i).order_finite
  exact (inferInstance : Algebra.IsIntegral k[X] ((S i).order))

variable {S} in
include H steps in
omit [IsScalarTower (ZMod p) (ZMod p)[X] Ω] in
/-- The chosen arithmetic boundary propagates through each *complete* round. -/
theorem PhysicalRun.all_boundaries (initial : (S 0).ArithmeticBoundary) (i : ℕ) : (S i).ArithmeticBoundary :=
  arithmeticBoundary_of_rounds S H initial (fun j => ⟨steps j⟩) i

variable {S} in
/-- A size-zero nonzero element of the union lies in the prime field at
its stage of birth, so is integral over the prime field. -/
theorem PhysicalRun.integral_of_zero_size (initial : (S 0).ArithmeticBoundary)
    (a : ring (completeOrders S H steps)) (hn : a≠0)
    (hz : (interleavedUnionLength (completeOrders S H steps) (completeOrders_integral S H steps)).degree a=0) :
    IsIntegral (ZMod p) a := by
  let A := completeOrders S H steps
  let D := ring A
  obtain ⟨i,hi⟩ := (mem_ring A).mp a.property
  let b : (S i).order := ⟨a,hi⟩
  have bn : b≠0 := fun h => hn (Subtype.ext (congrArg (fun z : (S i).order => (z:Ω)) h))
  obtain ⟨c,hc⟩ := (S i).constant_of_zero_size (PhysicalRun.all_boundaries H steps initial i) b bn hz
  have eq : algebraMap (ZMod p) D c=a := Subtype.ext hc
  exact eq ▸ isIntegral_algebraMap

/-- Ordinary divisor descent for the eventual protected finite list and a
single switched place for the fixed dividend give the full small-block
property in the union. The arithmetic boundary is propagated from the
initial stage and supplies the constant coefficient at the common cutoff. -/
theorem small_blocks_on_chronological_union (initial : (S 0).ArithmeticBoundary)
    (f : ring (completeOrders S H steps)) (hf : f≠0)
    (signed : ∃ c, ∀ j ≥ c, ∀ fj : (S j).order, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio)
    (sheets : ∃ c seed ord : ℕ, 0<seed ∧ ∀ i ≥ c, ∃ F : IntermediateField k Ω,
      NormalizedPairOrders F (((steps i).y:(steps i).ordinary.fields.arithmetic):Ω) f seed ord) :
    HasSmallBlockDivisors (interleavedUnionLength (completeOrders S H steps) (completeOrders_integral S H steps)) k
      (fun i => inclusion (completeOrders S H steps) (i+1) (steps i).outputRatio) f := by
  have boundary := PhysicalRun.all_boundaries H steps initial
  let A := completeOrders S H steps
  have inK (i : ℕ) : (A i : Set Ω) ⊆ (S i).fields.arithmetic := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  apply small_blocks_of_complete_rounds A (completeOrders_integral S H steps) (fun i => (S i).fields.arithmetic)
    (fun i => (S i).finiteArithmetic) inK (fun i => (steps i).outputRatio) f hf _ sheets
    (fun i => (S i).constant_of_zero_size (boundary i))
  obtain ⟨c,scalars⟩ := signed
  refine ⟨c,fun j hj fj same => (steps j).complete_scalar (boundary j) fj ?_ (scalars j hj fj same)⟩
  exact fun zero => hf (Subtype.ext (same.symm.trans (congrArg (fun z : (S j).order => (z:Ω)) zero)))

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
