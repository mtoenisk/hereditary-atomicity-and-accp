import HereditaryAtomicity.PrimeCounterexample.NonnormalRunRecursion
import HereditaryAtomicity.PrimeCounterexample.NonnormalChronologicalChoice

/-! # Recursing through the complete nonnormal physical schedule -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

attribute [local instance] Polynomial.algebra

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p]
variable [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [PerfectRing Ω p]
    [Algebra (ZMod p) Ω] [Algebra C Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower C C[X] Ω]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower C (RatFunc C) Ω]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]

/-- Choose the entire actual infinite physical run. The callbacks return
numerical lower bounds only. Every scheduled row and every protected
comparison is obtained by the preceding explicit geometric choices. -/
theorem exists_infinite_physical_run (seed : PhysicalStage p C Ω)
    (hz : 0<seed.rawLog (algebraMap (ZMod p)[X] seed.raw X))
    (ordinaryCut fireCut : ℕ → PhysicalStage p C Ω → ℕ) :
    ∃ H : ∀ i,PositiveHistory (p := p) (C := C) (Ω := Ω) i,
      (H 0).stage=seed ∧ (∀ i,∃ s : ChronologicalRound i (H i).stage (H (i+1)).stage (H i).history (H (i+1)).history,
        ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i) ∧
      ∃ A : ℕ →o Subalgebra (ZMod p)[X] Ω, (∀ i,A i=(H i).stage.order) ∧
        (∀ i,Module.Finite (ZMod p)[X] (A i)) ∧
        (∀ i (a : A i), ∃ j,∃ b ∈ Subfield.closure (A j : Set Ω),b^p=a) :=
  exists_infinite_physical_run_of_rounds seed hz ordinaryCut fireCut fun i S H hz' he =>
    exists_chronological_round i S H hz' he (ordinaryCut i) (fireCut i)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
