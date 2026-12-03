import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory
import HereditaryAtomicity.PrimeCounterexample.NonnormalRequestPoint
import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedReturn

/-! # The affine point serving all blocks after an ordinary step -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra C[X] Ω] [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower C[X] (RatFunc C) Ω] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [CharP Ω p]
variable {S T : PhysicalStage p C Ω} {i : ℕ} {P : PhysicalHistory S i} {Q : PhysicalHistory T (i+1)}

def PhysicalHistory.Separated (H : PhysicalHistory S i) : Prop :=
  ∀ (f : S.raw →+* AlgebraicClosure (ZMod p)) (j : Fin i), f (H.y j)=0 → f (H.e j.succ)≠0

omit [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p] in
theorem PhysicalHistory.Separated.map (sep : P.Separated) (inc : S.order≤T.order) :
    (P.map inc).Separated :=
  fun f j => sep (f.comp (PhysicalStage.liftRaw inc).toRingHom) j

omit [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p] in
theorem PhysicalHistory.Separated.append (sep : P.Separated) (x y : S.raw) (mul : P.e (Fin.last i)=x*y)
    (pair : ∀ f : S.raw →+* AlgebraicClosure (ZMod p), f y=0 → f x≠0) : (P.append x y mul).Separated := by
  intro f j
  induction j using Fin.lastCases with
  | last => simpa only [PhysicalHistory.append,Fin.succ_last,Fin.snoc_last] using pair f
  | cast j => simpa only [PhysicalHistory.append,Fin.succ_castSucc,Fin.snoc_castSucc] using sep f j

theorem ChronologicalRound.separated_xy (s : ChronologicalRound i S T P Q) (f : s.ordinary.raw →+* AlgebraicClosure (ZMod p)) :
    f s.y=0 → f s.x≠0 := by
  let O := s.ordinary
  let q := s.protectedChoice.codRestrict O.order.toSubring
    (fun a => s.ordinaryInclusion.raw (s.before.rawEquiv a).property)
    (O.rawEquiv s.x).property (O.rawEquiv s.y).property
  let φ := f.comp O.rawEquiv.symm.toRingHom
  have hx : φ (O.rawEquiv s.x)=f s.x := congrArg f (O.rawEquiv.symm_apply_apply _)
  have hy : φ (O.rawEquiv s.y)=f s.y := congrArg f (O.rawEquiv.symm_apply_apply _)
  intro h
  exact hx ▸ q.endpoint_ne_zero φ (hy.trans h)

theorem ChronologicalRound.separated_appended (s : ChronologicalRound i S T P Q) (old : P.Separated) :
    s.appended.Separated := ((old.map s.pure.inclusion).map s.ordinaryInclusion.raw).append s.x s.y s.product s.separated_xy

theorem ChronologicalRound.separated_next (s : ChronologicalRound i S T P Q) (old : P.Separated) :
    Q.Separated := s.retained.symm ▸ (s.separated_appended old).map s.path.extension.raw

namespace PhysicalRun
variable {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (step : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

include step in
theorem separated_history (i : ℕ) : (H i).Separated := by
  induction i with
  | zero => exact fun _ j => j.elim0
  | succ i ih => exact (step i).separated_next ih

/-- One point above the latest endpoint in any finite postordinary normalization
evaluates every request block nontrivially, even when many earlier endpoints
and ratios occur in the list. -/
theorem exists_normalized_batch_point (i : ℕ) (B : Type*) [CommRing B] [Algebra (ZMod p) B] [Algebra.FiniteType (ZMod p) B]
    (j : (step i).ordinary.raw →+* B)
    (nonunit : ¬IsUnit (j ((step i).appended.e (Fin.last (i+1))))) :
    ∃ β : B →ₐ[(ZMod p)] AlgebraicClosure (ZMod p), β (j (algebraMap (ZMod p)[X] (step i).ordinary.raw X))=0 ∧
      β (j (step i).y)≠0 ∧ ∀ r : RawRequest i, β (j ((step i).appended.requestBlock r))≠0 := by
  let s := step i
  let h := s.appended
  have sep := s.separated_appended (separated_history H step i)
  obtain ⟨β,hE,hY,hprod⟩ := exists_point_for_all_request_blocks (k := (ZMod p)) i (fun a => j (h.e a)) (fun a => j (h.y a))
    (fun a => by rw [h.product a,map_mul]) nonunit (fun β a => sep (β.toRingHom.comp j) a)
  refine ⟨β,h.seed ▸ hE 0,?_,?_⟩
  · simpa only [h,s,ChronologicalRound.appended,PhysicalHistory.append,Fin.snoc_last] using hY (Fin.last i)
  · intro r
    have E : j (h.requestBlock r) = r.block (fun a => if ha : a < i+1 then j (h.y ⟨a,ha⟩) else 1) := by
      rw [PhysicalHistory.requestBlock,RawRequest.block,RawRequest.block,map_prod]
      apply Finset.prod_congr rfl
      intro a ha
      rw [dite_eq_left (Finset.mem_range.mp ha),dite_eq_left (Finset.mem_range.mp ha),map_pow]
    exact E.symm ▸ hprod r

end PhysicalRun
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
