import HereditaryAtomicity.PrimeCounterexample.NonnormalChronologicalPreparation
import HereditaryAtomicity.PrimeCounterexample.NonnormalChronologicalTangent

/-! # Every request passing the numerical pole test fires on the realized run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero
attribute [local instance] Polynomial.algebra

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [hp : Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω] [IsScalarTower (ZMod p)[X] C[X] Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (steps : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

/-- The finite batch is exhaustive on all requests meeting the local numerical
size test. The preparation supplies the arithmetic roots, a common marked unit
point, and the noncritical terminal coordinate in its actual affine model. -/
theorem eligible_of_pole_test (i : ℕ) (r : RawRequest i)
    (positive : 0 < (steps i).ordinary.rawLog (steps i).x)
    (budget : 6 < (r.power:ℚ)*((steps i).ordinary.scale*(steps i).ordinary.rawLog ((steps i).appended.requestEndpoint r))/
      (r.rootPower p:ℚ)) :
    Nonempty (Eligible (steps i).ordinary (steps i).appended.requestEndpoint (steps i).appended.requestBlock r) :=
  eligible_of_pole_test_and_tangent H steps i r positive (steps i).noncritical_at_marked_ratio budget

/-- A recorded historical endpoint size suffices for a tangible firing row.
The index, chosen fields and the root coordinates are those of this very batch. -/
theorem served_of_historical_pole_test (i : ℕ) (r : RawRequest i)
    (positive : 0 < (steps i).ordinary.rawLog (steps i).x)
    (budget : 6 < (r.power:ℚ)*endpointSize H r.old/(r.rootPower p:ℚ)) :
    ∃ M N : PhysicalStage p C Ω, Nonempty (BatchExtension (steps i).ordinary M) ∧
      Nonempty (ServedAt r (endpoint H r.old) (r.block (ratio H steps)) ((steps i).cutoff M) M N) ∧
      Nonempty (BatchExtension N (stage (i+1))) := by
  let s := steps i
  have ready := eligible_of_pole_test H steps i r positive (by
    change 6 < (r.power:ℚ)*s.ordinary.rawSize (s.appended.requestEndpoint r)/(r.rootPower p:ℚ)
    rwa [request_size H steps])
  obtain ⟨M,N,pre,row,post⟩ := s.path.contains_eligible_firing r ready
  exact ⟨M,N,pre,(request_endpoint H steps i r) ▸ (request_block H steps i r) ▸ row,post⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun
