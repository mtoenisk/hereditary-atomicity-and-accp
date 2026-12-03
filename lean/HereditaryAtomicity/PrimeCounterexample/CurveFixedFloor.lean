import HereditaryAtomicity.PrimeCounterexample.CurveFixedRun
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedFloor

/-! # The actual geometric run with the balanced size floor on every preparation -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

variable (p : ℕ) [Fact p.Prime]

local instance (S : FixedStage p) : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance (S : FixedStage p) : Algebra (ZMod p) S.ring := ZMod.algebra _ _
attribute [local instance] finiteType_of_stage

/-- The same selected run realizes both kinds of geometric covers, the
strict endpoint chain, and the exclusion of all new elements of size at
most one during every balanced preparation. -/
theorem exists_fixed_field_run_with_floor
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k)
    (cutoff : ℕ → (s : GeometricStage p) → s.1.Request → ℕ) :
    ∃ T : Run (fun s : GeometricStage p => s.1), T.stage 0 = ⟨seedStage p, initialData p⟩ ∧
      T.prepared 0 = ⟨seedStage p, initialData p⟩ ∧
      (∀ i, Nonempty (OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))) ∧
      (∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
        ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        ∃ M : BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a, cutoff i (T.stage i) a ≤ M.auxPrime) ∧
      (∀ i (b : (T.prepared i).1.ring), (b : CommonField p) ∉ (T.stage i).1.ring →
        1 < (T.prepared i).1.poleLength.degree b) ∧
      (∀ i, 7 < T.poleLength.degree (T.endpoint i) ∧ T.poleLength.degree (T.endpoint i) ≤ 8 ∧
        0 < T.poleLength.degree (T.ratio i) ∧ T.poleLength.degree (T.ratio i) < 1 / (2 : ℝ)^(i+1)) ∧
      StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain := by
  classical
  let witness (i : ℕ) (s t : GeometricStage p) (w : CommonField p) : Prop :=
    ∃ a : s.1.Request, (a.val : CommonField p) = w ∧
      ∃ M : BalancedRoundModel p s.1 t.1 a, cutoff i s a ≤ M.auxPrime
  let bal (i : ℕ) (s t : GeometricStage p) (w : CommonField p) : Prop :=
    witness i s t w ∧ BalancedFloor p s.1 t.1
  have hb (i : ℕ) (s : GeometricStage p) (a : s.1.Request) :
      ∃ t : GeometricStage p, s.1.Split t.1 (a.val : CommonField p) ∧ bal i s t (a.val : CommonField p) := by
    obtain ⟨T,⟨J⟩,hs,hM,hfloor⟩ := s.2.exists_balanced_round_floor s.1 a (cutoff i s a)
    exact ⟨⟨T,J⟩,hs,⟨a,rfl,hM⟩,hfloor⟩
  obtain ⟨T,hseed,hprep,hO,hB,hbudget,hstrict⟩ := exists_seeded_geometric_run p hsu bal hb
  refine ⟨T,hseed,hprep,hO,fun i w hw => (hB i w hw).1,?_,hbudget,hstrict⟩
  intro i
  cases i with
  | zero =>
    have heq : T.prepared 0 = T.stage 0 := hprep.trans hseed.symm
    rw [heq]
    exact fun b h => (h b.property).elim
  | succ n =>
    have hge : 7 < (T.stage (n+1)).1.poleLength.degree (T.stage (n+1)).1.endpoint :=
      (hbudget (n+1)).1.trans_eq (T.poleLength_inclusion (n+1) _)
    exact (hB (n+1) _ rfl).2 hge

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
