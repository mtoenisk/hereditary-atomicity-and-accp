import HereditaryAtomicity.PrimeCounterexample.InterleavedPureLog
import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory
import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget

/-! # The seven-unit endpoint bound along the actual nonnormal schedule -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial WithZero

variable {p : ℕ} [hp : Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [CharP Ω p]

noncomputable def PhysicalStage.rawSize (S : PhysicalStage p C Ω) (a : S.raw) : ℚ := S.scale * S.rawLog a

variable {S T : PhysicalStage p C Ω} {i : ℕ} {P : PhysicalHistory S i} {Q : PhysicalHistory T (i+1)}

theorem FullPureStep.rawSize_map {d : ℕ} (s : FullPureStep S T d) (a : S.raw) :
    T.rawSize (PhysicalStage.liftRaw s.inclusion a)=S.rawSize a := by
  simp only [PhysicalStage.rawSize,s.scale,s.log_liftRaw,Int.cast_mul,Int.cast_natCast]
  push_cast
  field_simp [show (p:ℚ)≠0 by exact_mod_cast hp.out.ne_zero]

variable [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω]

private local instance endpointConstants (s : ChronologicalRound i S T P Q) : Fintype s.constants := s.finite

private theorem scaled_endpoint_identity (s l : ℚ) (m n : ℕ) (h : m+n ≠ 0) :
    s/((m+n:ℕ):ℚ)*(n*l) = s*l - s*l*m/((m+n:ℕ):ℚ) := by
  have hd : ((m+n:ℕ):ℚ) ≠ 0 := by exact_mod_cast h
  field_simp [hd]
  push_cast
  ring

theorem ChronologicalRound.size_recurrence (s : ChronologicalRound i S T P Q) :
    T.rawSize (Q.e (Fin.last (i+1))) =
      S.rawSize (P.e (Fin.last i)) - S.rawSize (P.e (Fin.last i)) * s.protectedChoice.choice.m /
        (s.protectedChoice.choice.m+s.protectedChoice.choice.n:ℕ) := by
  let a := P.e (Fin.last i)
  let q := s.protectedChoice.choice
  have post := s.path.extension.size (Subfield.inclusion s.ordinary.fields.contains (s.x:s.ordinary.fields.arithmetic))
    (Subfield.inclusion T.fields.contains (Q.e (Fin.last (i+1)):T.fields.arithmetic)) s.stored_last_e.symm
  change T.rawSize (Q.e (Fin.last (i+1)))=s.ordinary.rawSize s.x at post
  have pre := s.pure.rawSize_map a
  rw [post,← pre]
  change s.ordinary.scale*(s.ordinary.boundary (Subfield.inclusion s.ordinary.fields.contains
    (s.x:s.ordinary.fields.arithmetic))).log=_
  rw [s.scale,s.endpoint_pole _ rfl,Int.cast_mul,Int.cast_natCast]
  change s.before.scale/((q.m+q.n:ℕ):ℚ)*(q.n*(s.before.rawLog _ : ℚ))=
    s.before.rawSize _ - s.before.rawSize _ * q.m / ((q.m+q.n:ℕ):ℚ)
  exact scaled_endpoint_identity _ _ _ _ q.prime.ne_zero

theorem ChronologicalRound.size_stored_e (s : ChronologicalRound i S T P Q) (a : Fin (i+2)) :
    T.rawSize (Q.e a)=s.ordinary.rawSize (s.appended.e a) :=
  s.path.extension.size _ _ (s.stored_e a).symm

theorem ChronologicalRound.size_stored_old_e (s : ChronologicalRound i S T P Q) (a : Fin (i+1)) :
    T.rawSize (Q.e a.castSucc)=S.rawSize (P.e a) := by
  rw [s.size_stored_e]
  change s.ordinary.rawSize (Fin.snoc (α := fun _ : Fin (i+2) => s.ordinary.raw) _ s.x a.castSucc)=_
  rw [Fin.snoc_castSucc]
  exact (s.ordinaryInclusion.scaled_rawLog _).trans (s.pure.rawSize_map _)

namespace PhysicalRun

variable {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (step : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

noncomputable def endpointSize (i : ℕ) : ℚ := (stage i).rawSize ((H i).e (Fin.last i))

include step in
theorem historical_size (i : ℕ) (j : Fin (i+1)) :
    (stage i).rawSize ((H i).e j)=endpointSize H j.val := by
  induction i with
  | zero => obtain rfl := Fin.eq_zero j; rfl
  | succ i ih =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => exact ((step i).size_stored_old_e j).trans (ih j)

theorem request_size (i : ℕ) (r : RawRequest i) :
    (step i).ordinary.rawSize ((step i).appended.requestEndpoint r)=endpointSize H r.old :=
  ((step i).size_stored_e _).symm.trans (historical_size H step (i+1) _)

include step in
/-- Every finite latest endpoint still has size strictly greater than seven,
so fixing it as an old requested endpoint leaves enough room for a cover. -/
theorem seven_lt_endpoint (seed : (stage 0).rawSize ((H 0).e (Fin.last 0))=8) (i : ℕ) :
    7 < (stage i).rawSize ((H i).e (Fin.last i)) := by
  let v (i : ℕ) : ℚ := (stage i).rawSize ((H i).e (Fin.last i))
  let m (i : ℕ) := (step i).protectedChoice.choice.m
  let M (i : ℕ) := m i+(step i).protectedChoice.choice.n
  have room (i : ℕ) : 2^(i+4)*m i<M i := by
    have h := (step i).late
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
      (step i).protectedChoice.choice.loss
  have input (i : ℕ) : (v (i+1):ℝ)=(v i:ℝ)-(v i:ℝ)*m i/M i := by
    exact_mod_cast (step i).size_recurrence
  obtain ⟨⟨lower,_⟩,_⟩ := CurveSchedule.endpoint_budget m M (fun i => (v i:ℝ))
    (by exact_mod_cast seed) (fun n => (step n).protectedChoice.choice.m_pos) room input i
  have h : (7:ℝ)<v i := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) lower
  exact_mod_cast h

end PhysicalRun
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
