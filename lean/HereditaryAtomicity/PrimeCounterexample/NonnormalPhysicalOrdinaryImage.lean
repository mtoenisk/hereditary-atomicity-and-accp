import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalNormalImages
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # Ambient identification of the actual normalized signed ordinary chart -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    {S T : PhysicalStage p C Ω}

variable [CharP Ω p] {i : ℕ} {old : PhysicalHistory S i} {next : PhysicalHistory T (i+1)}

/-- The actual normalized signed chart and the literal affine image of
the ordinary stage are isomorphic over their common ambient values. -/
def ChronologicalRound.chartEquivNormal (Q : ChronologicalRound i S T old next) :
    Q.chart.ring ≃+* PhysicalNormalImage Q.ordinary.fields.arithmetic := by
  let K := Q.before.fields.arithmetic
  let y := ((Q.y:Q.ordinary.fields.arithmetic):Ω)
  let K' := K⟮y⟯
  refine physicalNormalizedChartEquiv _ (K'.val.restrictScalars (ZMod p)[X]) Q.chart.ring.toSubring ?_ ?_
  · intro w
    constructor
    · rintro ⟨b,rfl⟩
      exact Q.arithmetic_field.ge b.property
    · intro hw
      exact ⟨⟨w,Q.arithmetic_field.le hw⟩,rfl⟩
  · intro b
    change b ∈ Q.chart.ring.restrictScalars (ZMod p)[X] ↔ IsIntegral (ZMod p)[X] b
    rw [Q.chart.normalized]
    rfl

theorem ChronologicalRound.chartEquivNormal_val (Q : ChronologicalRound i S T old next) (a : Q.chart.ring) :
    (Q.chartEquivNormal a : Ω)=((a:Q.before.fields.arithmetic⟮((Q.y:Q.ordinary.fields.arithmetic):Ω)⟯):Ω) := rfl

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
