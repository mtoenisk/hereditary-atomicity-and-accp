import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointLifts
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps

/-! # Ordinary point continuations and balanced children on the arithmetic union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedEndpoints CharTwoCounterexample TwoEndpointTower
variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

def markedEndpointAt (i : ℕ) : V.stage i := V.stageEquiv i (V.state i).endpoint

def ratioAt (i : ℕ) : V.stage (i+1) := ⟨V.y i,V.y_prior _ _ (Nat.lt_succ_self _)⟩

/-- The final carrier of the balanced refinement is the next arithmetic stage. -/
def postStage (i : ℕ) : (V.post i).ring ≃+* V.stage (i+1) :=
  (RingEquiv.subringCongr (show (V.post i).ring = V.ring (i+1) from
    (congrArg State.A (V.next_eq i)).symm)).trans (V.stageEquiv (i+1))

theorem postStage_endpoint (i : ℕ) :
    V.postStage i (Subring.inclusion (V.post i).inc (V.round i).chosen.x) = V.markedEndpointAt (i+1) := by
  apply Subtype.ext
  exact V.e_next i

/-- Only the selected ordinary component needs two zero lifts.
Any subsequent finite refinement preserves both choices. -/
structure OrdinaryFibres : Prop where
  endpoint : ∀ i (P : V.ring i →+* ConstantClosure p), P (V.state i).endpoint = 0 →
    ∃ Q : (V.round i).chosen.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).chosen.inc) = P ∧ Q (V.round i).chosen.x = 0
  ratio : ∀ i (P : V.ring i →+* ConstantClosure p), P (V.state i).endpoint = 0 →
    ∃ Q : (V.round i).chosen.A →+* ConstantClosure p,
      Q.comp (Subring.inclusion (V.round i).chosen.inc) = P ∧ Q (V.round i).chosen.y = 0

theorem lifts_of_ordinary_fibres (H : V.OrdinaryFibres) :
    Lifts V.stage V.markedEndpointAt V.ratioAt p V.stage_mono := by
  have lift (i : ℕ) (P : V.stage i →+* ConstantClosure p) (z : (V.round i).chosen.A)
      (Q : (V.round i).chosen.A →+* ConstantClosure p)
      (hQ : Q.comp (Subring.inclusion (V.round i).chosen.inc) = P.comp (V.stageEquiv i).toRingHom)
      (hz : Q z = 0) :
      ∃ R : V.stage (i+1) →+* ConstantClosure p,
        R.comp (Subring.inclusion (V.stage_mono (Nat.le_succ i))) = P ∧
        R (V.postStage i (Subring.inclusion (V.post i).inc z)) = 0 := by
    obtain ⟨T,hT⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion (V.post i).inc)
      (Subring.inclusion_injective _) (V.post i).finite.to_isIntegral Q
    refine ⟨T.comp (V.postStage i).symm.toRingHom,RingHom.ext fun b => ?_,?_⟩
    · let c := (V.stageEquiv i).symm b
      have h := (RingHom.congr_fun hT (Subring.inclusion (V.round i).chosen.inc c)).trans (RingHom.congr_fun hQ c)
      exact h.trans (congrArg P ((V.stageEquiv i).apply_symm_apply b))
    · change T ((V.postStage i).symm (V.postStage i (Subring.inclusion (V.post i).inc z))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact (RingHom.congr_fun hT z).trans hz
  constructor <;> intro i P hP
  · obtain ⟨Q,hQ,h⟩ := H.endpoint i (P.comp (V.stageEquiv i).toRingHom) hP
    simpa only [V.postStage_endpoint] using lift i P _ Q hQ h
  · obtain ⟨Q,hQ,h⟩ := H.ratio i (P.comp (V.stageEquiv i).toRingHom) hP
    exact lift i P _ Q hQ h

private theorem exists_zero_of_nonunit {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] [Algebra.FiniteType (ZMod p) R] (x : R) (hn : ¬ IsUnit x) :
    ∃ P : R →+* ConstantClosure p, P x = 0 := by
  obtain ⟨m,hm,hM⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun h => hn (Ideal.span_singleton_eq_top.mp h))
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite (ZMod p) (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let g : (R ⧸ m) →ₐ[ZMod p] ConstantClosure p := IsAlgClosed.lift
  have hx : Ideal.Quotient.mk m x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hM (Ideal.subset_span (Set.mem_singleton x)))
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk m),(congrArg g hx).trans (map_zero g)⟩

/-- Any old affine endpoint admits a closed geometric zero whenever the
endpoint is a nonunit in its finite stage. -/
theorem endpoint_point_of_nonunit (i : ℕ) [Algebra (ZMod p) (V.round i).chosen.A]
    [Algebra.FiniteType (ZMod p) (V.round i).chosen.A] (hn : ¬ IsUnit (V.round i).chosen.x) :
    ∃ P : (V.round i).chosen.A →+* ConstantClosure p, P (V.round i).chosen.x = 0 :=
  exists_zero_of_nonunit (V.round i).chosen.x hn

/-- Both actual balanced coordinates survive at the next official endpoint.
They may be represented in the current refinement independently of the stage
where the request was originally registered. -/
theorem split_of_refined_children {i : ℕ} {w : V.unionRing}
    (H : Children (ConstantClosure p) p (⟨(V.round i).chosen.A,fun _ => (V.round i).chosen.x,1⟩)
      (⟨(V.post i).ring,fun _ => (V.post i).enlarge.endpoint,1⟩) (V.post i).inc (w : U))
    (P : (V.round i).chosen.A →+* ConstantClosure p) (hP : P (V.round i).chosen.x = 0) :
    ∃ (b c : V.unionRing) (m n : ℕ), b*c = w ∧ ¬p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
      Survives V.stage V.markedEndpointAt p b ∧ Survives V.stage V.markedEndpointAt p c := by
  obtain ⟨b,c,m,n,hbc,hp,hs,hrel,pts⟩ := H
  let j := (V.stage (i+1)).subtype.comp (V.postStage i).toRingHom
  have survives (z : (V.post i).ring) (Q : (V.post i).ring →+* ConstantClosure p)
      (hQ : Q.comp (Subring.inclusion (V.post i).inc) = P) (hz : Q z ≠ 0) :
      Survives V.stage V.markedEndpointAt p (j z) := by
    refine ⟨i+1,V.postStage i z,Q.comp (V.postStage i).symm.toRingHom,rfl,?_,?_⟩
    · rw [← V.postStage_endpoint i]
      change Q ((V.postStage i).symm (V.postStage i (Subring.inclusion (V.post i).inc (V.round i).chosen.x))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact (RingHom.congr_fun hQ (V.round i).chosen.x).trans hP
    · simpa using hz
  obtain ⟨⟨B,hB,hb⟩,⟨C,hC,hc⟩⟩ := pts P
  exact ⟨j b,j c,m,n,Subtype.ext hbc,hp,hs,by simpa only [map_add,map_pow,map_one] using congrArg j hrel,
    survives b B hB hb,survives c C hC hc⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run
