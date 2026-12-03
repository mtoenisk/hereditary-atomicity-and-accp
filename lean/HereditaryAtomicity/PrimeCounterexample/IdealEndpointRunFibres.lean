import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRawSurvival
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointLifts
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps

/-! # Active marked splits and balanced children on the arithmetic union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedEndpoints CharTwoCounterexample TwoEndpointTower MixedAdaptiveTower IdealEndpointSurvival
variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ}
variable (V : IdealEndpointAdaptiveTower.Run p u hℓ)

def markedEndpointAt (i : ℕ) : V.stage i := V.stageEquiv i (V.state i).base.endpoint

def ratioAt (i : ℕ) : V.stage (i+1) := ⟨V.ratio i,V.y_prior _ _ (Nat.lt_succ_self _)⟩

/-- The final carrier of the balanced refinement is the next arithmetic stage. -/
def postStage (i : ℕ) : (V.post i).ring ≃+* V.stage (i+1) :=
  (RingEquiv.subringCongr (show (V.post i).ring = V.ring (i+1) from
    (congrArg (fun Z => Z.base.A) (V.next_eq i)).symm)).trans (V.stageEquiv (i+1))

theorem postStage_endpoint (i : ℕ) :
    V.postStage i (Subring.inclusion (V.post i).inc (V.round i).selected.H') = V.markedEndpointAt (i+1) := by
  apply Subtype.ext
  exact V.e_next i

/-- Only the selected ordinary component needs two zero lifts.
Any subsequent finite refinement preserves both choices. -/
structure OrdinaryFibres : Prop where
  endpoint : ∀ i (P : V.ring i →+* ConstantClosure p), P (V.state i).base.endpoint = 0 →
    ∃ Q : (V.round i).selected.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).selected.inc) = P ∧ Q (V.round i).selected.H' = 0
  ratio : ∀ i (P : V.ring i →+* ConstantClosure p), P (V.state i).base.endpoint = 0 →
    ∃ Q : (V.round i).selected.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).selected.inc) = P ∧ Q (V.round i).selected.y = 0

theorem lifts_of_ordinary_fibres (H : V.OrdinaryFibres) :
    Lifts V.stage V.markedEndpointAt V.ratioAt p V.stage_mono := by
  have lift (i : ℕ) (P : V.stage i →+* ConstantClosure p) (z : (V.round i).selected.A)
      (Q : (V.round i).selected.A →+* ConstantClosure p)
      (hQ : Q.comp (Subring.inclusion (V.round i).selected.inc) = P.comp (V.stageEquiv i).toRingHom)
      (hz : Q z = 0) :
      ∃ R : V.stage (i+1) →+* ConstantClosure p,
        R.comp (Subring.inclusion (V.stage_mono (Nat.le_succ i))) = P ∧
        R (V.postStage i (Subring.inclusion (V.post i).inc z)) = 0 := by
    obtain ⟨T,hT⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion (V.post i).inc)
      (Subring.inclusion_injective _) (V.post i).finite.to_isIntegral Q
    refine ⟨T.comp (V.postStage i).symm.toRingHom,RingHom.ext fun b => ?_,?_⟩
    · let c := (V.stageEquiv i).symm b
      have h := (RingHom.congr_fun hT (Subring.inclusion (V.round i).selected.inc c)).trans (RingHom.congr_fun hQ c)
      exact h.trans (congrArg P ((V.stageEquiv i).apply_symm_apply b))
    · change T ((V.postStage i).symm (V.postStage i (Subring.inclusion (V.post i).inc z))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact (RingHom.congr_fun hT z).trans hz
  constructor <;> intro i P hP
  · obtain ⟨Q,hQ,h⟩ := H.endpoint i (P.comp (V.stageEquiv i).toRingHom) hP
    simpa only [V.postStage_endpoint] using lift i P _ Q hQ h
  · obtain ⟨Q,hQ,h⟩ := H.ratio i (P.comp (V.stageEquiv i).toRingHom) hP
    exact lift i P _ Q hQ h

/-- Both actual balanced coordinates survive at the next official endpoint.
They may be represented in the current refinement independently of the stage
where the request was originally registered. -/
theorem split_of_refined_children {i : ℕ} {w : V.unionRing}
    (H : Children (ConstantClosure p) p (⟨(V.round i).selected.A,fun _ => (V.round i).selected.H',1⟩)
      (⟨(V.post i).ring,fun _ => (V.post i).enlarge.endpoint,1⟩) (V.post i).inc (w : U))
    (P : (V.round i).selected.A →+* ConstantClosure p) (hP : P (V.round i).selected.H' = 0) :
    ∃ (b c : V.unionRing) (m n : ℕ), b*c = w ∧ ¬p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
      MixedEndpoints.Survives V.stage V.markedEndpointAt p b ∧ MixedEndpoints.Survives V.stage V.markedEndpointAt p c := by
  obtain ⟨b,c,m,n,hbc,hp,hs,hrel,pts⟩ := H
  let j := (V.stage (i+1)).subtype.comp (V.postStage i).toRingHom
  have survives (z : (V.post i).ring) (Q : (V.post i).ring →+* ConstantClosure p)
      (hQ : Q.comp (Subring.inclusion (V.post i).inc) = P) (hz : Q z ≠ 0) :
      MixedEndpoints.Survives V.stage V.markedEndpointAt p (j z) := by
    refine ⟨i+1,V.postStage i z,Q.comp (V.postStage i).symm.toRingHom,rfl,?_,?_⟩
    · rw [← V.postStage_endpoint i]
      change Q ((V.postStage i).symm (V.postStage i (Subring.inclusion (V.post i).inc (V.round i).selected.H'))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact (RingHom.congr_fun hQ (V.round i).selected.H').trans hP
    · simpa using hz
  obtain ⟨⟨B,hB,hb⟩,⟨C,hC,hc⟩⟩ := pts P
  exact ⟨j b,j c,m,n,Subtype.ext hbc,hp,hs,by simpa only [map_add,map_pow,map_one] using congrArg j hrel,
    survives b B hB hb,survives c C hC hc⟩

/-- The current ideal in the copy of the arithmetic stage inside the union. -/
def markedIdealAt (i : ℕ) : Ideal (V.stage i) := (V.state i).J.map (V.stageEquiv i).toRingHom

theorem markedIdealAt_pow (i : ℕ) : V.markedIdealAt i ^ ℓ = Ideal.span {V.markedEndpointAt i} := by
  let f : (V.state i).base.A →+* V.stage i := (V.stageEquiv i).toRingHom
  have hp := congrArg (Ideal.map f) (V.state i).power
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at hp
  exact hp

theorem survives_iff (w : V.unionRing) :
    RawSurvives (F := ConstantClosure p) V.stage V.markedIdealAt w ↔ MixedEndpoints.Survives V.stage V.markedEndpointAt p w := by
  constructor <;> rintro ⟨i,a,P,ha,hP,hv⟩
  · exact ⟨i,a,P,ha,(kills_iff_generator_zero _ hℓ (V.markedIdealAt_pow i) _).mp hP,hv⟩
  · exact ⟨i,a,P,ha,(kills_iff_generator_zero _ hℓ (V.markedIdealAt_pow i) _).mpr hP,hv⟩

/-- The selected-component active-point theorem immediately gives the two
arithmetic lift hypotheses after every actual prepared refinement. -/
theorem fibres_of_marked (lift : ∀ i (P : V.ring i →+* ConstantClosure p), (V.state i).J ≤ RingHom.ker P →
    (∃ Q : (V.round i).selected.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).selected.inc) = P ∧ (V.round i).selected.J' ≤ RingHom.ker Q ∧
      Q (V.round i).selected.y ≠ 0) ∧ ∃ Q : (V.round i).selected.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).selected.inc) = P ∧ Q (V.round i).selected.y = 0) :
    V.OrdinaryFibres := by
  have act (i : ℕ) (P : V.ring i →+* ConstantClosure p) (hP : P (V.state i).base.endpoint = 0) :=
    lift i P ((kills_iff_generator_zero _ hℓ (V.state i).power P).mpr hP)
  constructor
  · intro i P hP
    obtain ⟨Q,hQ,hJ,_⟩ := (act i P hP).1
    exact ⟨Q,hQ,(kills_iff_generator_zero _ hℓ (V.round i).selected.power Q).mp hJ⟩
  · intro i P hP
    exact (act i P hP).2

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
