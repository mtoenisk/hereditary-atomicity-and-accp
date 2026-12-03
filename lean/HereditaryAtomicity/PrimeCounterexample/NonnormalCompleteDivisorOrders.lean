import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # Coordinates and cofinal affine orders of the completed rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [CharP Ω p]

section
variable {S T : PhysicalStage p C Ω} {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}

/-- The selected signed ratio viewed in the affine ordinary order. -/
def ChronologicalRound.ordinaryRatio (s : ChronologicalRound i S T H H') : s.ordinary.order :=
  ⟨((s.y:s.ordinary.fields.arithmetic):Ω),s.y,s.y.property,rfl⟩

/-- Inclusion of the actual outputs of consecutive complete rounds. -/
theorem ChronologicalRound.output_le (s : ChronologicalRound i S T H H') : S.order≤T.order :=
  (s.pure.inclusion.trans s.ordinaryInclusion.raw).trans s.path.extension.raw

/-- The same physical ratio remains in the completed order after every
eligible firing on the finite request list. -/
def ChronologicalRound.outputRatio (s : ChronologicalRound i S T H H') : T.order :=
  Subalgebra.inclusion s.path.extension.raw s.ordinaryRatio

end

variable (S : ℕ → PhysicalStage p C Ω) (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))

/-- The complete outputs alone are cofinal in the affine chronology. -/
def completeOrders : ℕ →o Subalgebra (ZMod p)[X] Ω :=
  ⟨fun i => (S i).order,monotone_nat_of_le_succ fun i => (steps i).output_le⟩

namespace PhysicalRun
variable {S}
local notation "A" => completeOrders S H steps
local notation "D" => ring A

/-- The endpoints and ratios in the complete-round union are the same
coordinates evaluated by the ordinary comparison. -/
def unionEndpoint (i : ℕ) : D := inclusion A i ((S i).rawEquiv ((H i).e (Fin.last i)))

def unionRatio (i : ℕ) : D := inclusion A (i+1) (steps i).outputRatio

end PhysicalRun
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
