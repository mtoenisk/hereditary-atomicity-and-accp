import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFairSchedule

/-! # Fair balanced repairs between the selected ordinary rounds

A balanced preparation keeps the ordinary endpoint and the field of constants.
Its finite inclusion preserves all converged point and reservation conclusions.
The finite action stores the repair certificate and the following geometric
invariant for precisely the chosen embedded ring.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped Classical
open MixedRoundPreparation

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
variable {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable {Q : (i : ℕ) → State p S i → Type*} (G : Policy u a ha Q)

/-- Carry the ordinary geometric certificates and the successful balanced
action at the same stage, with an explicit witness when a job is serviced. -/
structure FairRun (eligible : ∀ i, State p S i → U → Prop)
    (served : ∀ i (Z : State p S i) (R : Round u a ha Z), U → Refinement R.chosen.next → Prop)
    extends toCertifiedRun : CertifiedRun G where
  job : ℕ → Option U
  repaired : ∀ i z, job i = some z → served i (state i) (round i) z (post i)
  eligible_at : ∀ i z, job i = some z → eligible i (state i) z
  unique : ∀ i j z, job i = some z → job j = some z → i=j
  fair : ∀ z, (∃ j, ∀ i ≥ j, eligible i (state i) z) → ∃ i, job i = some z

theorem exists_fairRun [IsAlgClosed U] [Countable U]
    (eligible : ∀ i, State p S i → U → Prop)
    (served : ∀ i (Z : State p S i) (R : Round u a ha Z), U → Refinement R.chosen.next → Prop)
    (count : Count u a ha Q G) (Z₀ : State p S 0) (v₀ : Q 0 Z₀)
    (repair : ∀ i (Z : State p S i) (v : Q i Z) (Y : GoodRound G Z v) (z : U),
      eligible i Z z → ∃ P : Refinement Y.round.chosen.next,
        served i Z Y.round z P ∧ Nonempty (Q (i+1) P.enlarge)) :
    ∃ V : FairRun G eligible served, V.state 0 = Z₀ := by
  let X (i : ℕ) := (Z : State p S i) × Q i Z
  let ok (i : ℕ) (x : X i) := eligible i x.1
  let act (i : ℕ) (x : X i) (job : Option U) :=
    (Y : GoodRound G x.1 x.2) × (P : Refinement Y.round.chosen.next) ×
      {v : Q (i+1) P.enlarge // ∀ z, job=some z → served i x.1 Y.round z P}
  let next (i : ℕ) (x : X i) (job : Option U) (c : act i x job) : X (i+1) := ⟨c.2.1.enlarge,c.2.2.val⟩
  obtain ⟨V,h₀⟩ := FairMixedSchedule.exists_history ok act next (⟨Z₀,v₀⟩ : X 0) (by
    intro i x job valid
    obtain ⟨Y⟩ := next_round G count i x.1 x.2
    cases job with
    | none =>
      refine ⟨⟨Y,Refinement.identity _,⟨?_,by simp⟩⟩⟩
      simpa using Y.successor
    | some z =>
      obtain ⟨P,hP,hv⟩ := repair i x.1 x.2 Y z (valid z rfl)
      exact ⟨⟨Y,P,⟨hv.some,fun v he => (Option.some.inj he) ▸ hP⟩⟩⟩)
  let A (i : ℕ) := V.action i
  let run : Run (p := p) (u := u) (a := a) (ha := ha) := ⟨fun i => (V.state i).1,
    fun i => (A i).1.round,fun i => (A i).2.1,fun i => congrArg Sigma.fst (V.next_eq i)⟩
  let cert : CertifiedRun G := ⟨run,fun i => (V.state i).2,fun i => (A i).1.requested,
    fun i => (A i).1.ready,fun i => (A i).1.open_eq⟩
  exact ⟨⟨cert,V.job,fun i => (A i).2.2.property,V.eligible_at,V.unique,V.fair⟩,congrArg Sigma.fst h₀⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
