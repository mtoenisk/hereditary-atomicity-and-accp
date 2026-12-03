import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalServedInterval
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalOrdinaryImage

/-! # The normalized spacer on a recorded chronological round -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    {S T P M : PhysicalStage p C Ω}


variable [CharP Ω p]

omit [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
theorem FullPureStep.affineNormal_le {d : ℕ} (step : FullPureStep S P d) :
    (PhysicalNormalImage S.fields.arithmetic).toSubring ≤ (PhysicalNormalImage P.fields.arithmetic).toSubring := by
  intro a ha
  obtain ⟨hK,hi⟩ := (mem_physicalNormal _).mp ha
  apply (mem_physicalNormal _).mpr
  refine ⟨?_,hi⟩
  change a ∈ P.fields.arithmetic.toSubfield
  rw [step.arithmetic]
  exact S.fields.arithmetic.toSubalgebra.pow_mem hK _

variable {i : ℕ} {old : PhysicalHistory S i} {next : PhysicalHistory T (i+1)}

set_option maxHeartbeats 900000 in
/-- The ordinary chart recorded by the scheduler, after its pure
preparation and any chosen prefix of the following batch. Both exposed
coordinates have precisely the ambient values retained by the history. -/
def ChronologicalRound.normalizedSpacer (Q : ChronologicalRound i S T old next)
    (pre : BatchExtension Q.ordinary M) :
    NormalizedSpacer (PhysicalNormalImage S.fields.arithmetic).toSubring
      (PhysicalNormalImage M.fields.arithmetic).toSubring
      (S.normalElement (old.e (Fin.last i)))
      (Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.x))
      (Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.y)) := by
  letI : Fintype Q.constants := Q.finite
  let K := Q.before.fields.arithmetic
  let y := ((Q.y:Q.ordinary.fields.arithmetic):Ω)
  let K' := K⟮y⟯
  let V := Q.chart.ring
  let target := Q.chartEquivNormal
  let J := Q.chart.signed.toRingEquiv.trans target
  let source := (physicalNormalEquiv K).toRingEquiv
  let first := Q.ordinaryInclusion.affineNormal_le
  have old_value : source Q.chart.old=Subring.inclusion Q.pure.affineNormal_le (S.normalElement (old.e (Fin.last i))) :=
    Subtype.ext (Q.chart.old_value.trans (PhysicalStage.liftRaw_val _ _))
  have coeff : J.toRingHom.comp (algebraMap (integralClosure (ZMod p)[X] K) _)=
      (Subring.inclusion first).comp source.toRingHom := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun b : V => ((b:K'):Ω)) (Q.chart.signed.commutes a)
  let spacer := NormalizedSpacer.of_signed_model Q.pure.affineNormal_le first pre.affineNormal_le
    (integral_raw_to_union _ _ _ fun b => ((mem_physicalNormal _).mp b.property).2)
    pre.affineNormal_integral source _ Q.chart.old old_value Q.chart.polynomial
    Q.protectedChoice.choice.m_pos Q.chart.degree Q.chart.constant J coeff
  have he : Subring.inclusion pre.affineNormal_le
      (J (endpoint Q.chart.old 0 Q.chart.polynomial Q.protectedChoice.choice.m Q.protectedChoice.choice.n)) =
      Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.x) := Subtype.ext Q.chart.endpoint
  have hy : Subring.inclusion pre.affineNormal_le
      (J (ratio Q.chart.old 0 Q.chart.polynomial Q.protectedChoice.choice.m Q.protectedChoice.choice.n)) =
      Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.y) := Subtype.ext Q.chart.ratio
  exact he ▸ hy ▸ spacer

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
