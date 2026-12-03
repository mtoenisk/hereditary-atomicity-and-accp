import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # Historical coordinates of the interleaved nonnormal run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra C[X] Ω] [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower C[X] (RatFunc C) Ω] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [CharP Ω p]

abbrev PhysicalStage.value (S : PhysicalStage p C Ω) (a : S.raw) : Ω := ((a:S.fields.arithmetic):Ω)

variable {S T : PhysicalStage p C Ω} {i : ℕ} {P : PhysicalHistory S i} {Q : PhysicalHistory T (i+1)}

def ChronologicalRound.appended (s : ChronologicalRound i S T P Q) : PhysicalHistory s.ordinary (i+1) :=
  ((P.map s.pure.inclusion).map s.ordinaryInclusion.raw).append s.x s.y s.product

theorem ChronologicalRound.stored_e (s : ChronologicalRound i S T P Q) (a : Fin (i+2)) :
    T.value (Q.e a)=s.ordinary.value (s.appended.e a) := by
  have h := congrArg (fun H : PhysicalHistory T (i+1) => T.value (H.e a)) s.retained
  exact h.trans (PhysicalStage.liftRaw_val _ _)

theorem ChronologicalRound.stored_y (s : ChronologicalRound i S T P Q) (a : Fin (i+1)) :
    T.value (Q.y a)=s.ordinary.value (s.appended.y a) := by
  have h := congrArg (fun H : PhysicalHistory T (i+1) => T.value (H.y a)) s.retained
  exact h.trans (PhysicalStage.liftRaw_val _ _)

theorem ChronologicalRound.stored_old_e (s : ChronologicalRound i S T P Q) (a : Fin (i+1)) :
    T.value (Q.e a.castSucc)=S.value (P.e a) := by
  rw [s.stored_e]
  change s.ordinary.value (Fin.snoc (α := fun _ : Fin (i+2) => s.ordinary.raw) _ s.x a.castSucc)=_
  rw [Fin.snoc_castSucc]
  exact (PhysicalStage.liftRaw_val s.ordinaryInclusion.raw _).trans (PhysicalStage.liftRaw_val s.pure.inclusion _)

theorem ChronologicalRound.stored_old_y (s : ChronologicalRound i S T P Q) (a : Fin i) :
    T.value (Q.y a.castSucc)=S.value (P.y a) := by
  rw [s.stored_y]
  change s.ordinary.value (Fin.snoc (α := fun _ : Fin (i+1) => s.ordinary.raw) _ s.y a.castSucc)=_
  rw [Fin.snoc_castSucc]
  exact (PhysicalStage.liftRaw_val s.ordinaryInclusion.raw _).trans (PhysicalStage.liftRaw_val s.pure.inclusion _)

theorem ChronologicalRound.stored_last_e (s : ChronologicalRound i S T P Q) :
    T.value (Q.e (Fin.last (i+1)))=s.ordinary.value s.x := by
  rw [s.stored_e]
  apply congrArg s.ordinary.value
  exact Fin.snoc_last (α := fun _ : Fin (i+2) => s.ordinary.raw) s.x _

theorem ChronologicalRound.stored_last_y (s : ChronologicalRound i S T P Q) :
    T.value (Q.y (Fin.last i))=s.ordinary.value s.y := by
  rw [s.stored_y]
  apply congrArg s.ordinary.value
  exact Fin.snoc_last (α := fun _ : Fin (i+1) => s.ordinary.raw) s.y _

omit [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p] in
theorem PhysicalHistory.endpoint_dvd_seed (H : PhysicalHistory S i) (a : Fin (i+1)) :
    H.e a ∣ algebraMap (ZMod p)[X] S.raw X := by
  rw [← H.seed]
  obtain ⟨j,hj⟩ := a
  induction j with
  | zero => exact dvd_rfl
  | succ j ih =>
    let b : Fin i := ⟨j,by omega⟩
    exact (show H.e b.succ ∣ H.e b.castSucc from ⟨H.y b,H.product b⟩).trans (ih (by omega))

namespace PhysicalRun

variable {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (step : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

def endpoint (i : ℕ) : Ω := (stage i).value ((H i).e (Fin.last i))
def ratio (i : ℕ) : Ω := (step i).ordinary.value (step i).y

include step in
theorem historical_endpoint (i : ℕ) (j : Fin (i+1)) : (stage i).value ((H i).e j)=endpoint H j.val := by
  induction i with
  | zero => obtain rfl := Fin.eq_zero j; rfl
  | succ i ih =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => exact ((step i).stored_old_e j).trans (ih j)

theorem historical_ratio (i : ℕ) (j : Fin i) : (stage i).value ((H i).y j)=ratio H step j.val := by
  induction i with
  | zero => exact j.elim0
  | succ i ih =>
    induction j using Fin.lastCases with
    | last => exact (step i).stored_last_y
    | cast j => exact ((step i).stored_old_y j).trans (ih j)

theorem new_endpoint (i : ℕ) : (step i).ordinary.value (step i).x=endpoint H (i+1) :=
  (step i).stored_last_e.symm

theorem request_endpoint (i : ℕ) (r : RawRequest i) :
    (step i).ordinary.value ((step i).appended.requestEndpoint r)=endpoint H r.old :=
  ((step i).stored_e _).symm.trans (historical_endpoint H step (i+1) _)

theorem request_block (i : ℕ) (r : RawRequest i) :
    (step i).ordinary.value ((step i).appended.requestBlock r)=r.block (ratio H step) := by
  let s := step i
  let v := IsScalarTower.toAlgHom (ZMod p)[X] s.ordinary.raw Ω
  change v (∏ j ∈ Finset.range (i+1), (if hj : j < i+1 then s.appended.y ⟨j,hj⟩ else 1)^r.exponent j)=_
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [dite_eq_left h,map_pow]
  exact congrArg (· ^ r.exponent j) ((s.stored_y ⟨j,h⟩).symm.trans (historical_ratio H step (i+1) _))

theorem old_ratio_mem (i j : ℕ) (hj : j < i) : ratio H step j ∈ (step i).before.order := by
  let a := (H i).y ⟨j,hj⟩
  have h := historical_ratio H step i ⟨j,hj⟩
  apply (step i).pure.inclusion
  rw [← h]
  exact ((stage i).rawEquiv a).property

end PhysicalRun
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
