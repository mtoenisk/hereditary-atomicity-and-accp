import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAdaptiveRound
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFairSchedule

/-! # Fair iteration of the finite cubic selector with two alternating endpoints -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedConstantChoice
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} (u : Fin s → S) (eligible : (i : ℕ) → State p S i → U → Prop)

/-- The actual selected components, labels, cubic constants, and prime-field
reservations remain available on the same run that serves balanced jobs. -/
structure History where
  stage : (i : ℕ) → State p S i
  job : ℕ → Option U
  choice : ∀ i, Choice (stage i) u (job i)
  next_eq : ∀ i, stage (i+1) = (choice i).next
  lifts : ∀ i, (choice i).Lifts
  eligible_at : ∀ i w, job i = some w → eligible i (stage i) w
  unique : ∀ i j w, job i = some w → job j = some w → i=j
  fair : ∀ w, (∃ j, ∀ i ≥ j, eligible i (stage i) w) → ∃ i, job i = some w

variable {u eligible}

def History.run (V : History u eligible) :
    Run (fun Z : (i : ℕ) × State p S i => Z.2.k) (fun Z => Z.2.marked)
      (fun Z => eligible Z.1 Z.2) p (ConstantClosure p) where
  stage := fun i => ⟨i,V.stage i⟩
  job := V.job
  constants := monotone_nat_of_le_succ fun i => by
    change (V.stage i).k ≤ (V.stage (i+1)).k
    rw [V.next_eq]
    intro x hx
    exact (V.choice i).chosen.K.algebraMap_mem ⟨x,hx⟩
  round := by
    intro i
    change Round _ p i (V.stage i).marked (V.job i) (V.stage (i+1)).marked
    rw [V.next_eq]
    exact ⟨_,(V.choice i).before,(V.choice i).ordinary (V.lifts i),(V.choice i).children⟩
  eligible_at_split := V.eligible_at
  unique := V.unique
  fair := V.fair

def History.extensionDegree (V : History u eligible) (i : ℕ) :=
  Module.finrank ((V.stage i).afterPreparation (V.choice i).prepared (V.choice i).before (V.choice i).finiteBefore).k (V.choice i).chosen.K

/-- Current constant degree avoids every earlier recorded splitting field. -/
theorem History.reserved (V : History u eligible) {j i : ℕ} (hj : j < i) :
    (V.extensionDegree i).Prime ∧
    V.extensionDegree i ∉ (V.choice j).chosen.reserved.primeFactors := by
  have hmono : Monotone fun i => (V.stage i).banned := monotone_nat_of_le_succ fun n => by
    rw [V.next_eq n]
    exact Finset.subset_union_left
  refine ⟨(V.choice i).chosen.prime,fun h => (V.choice i).chosen.allowed ?_⟩
  apply hmono (show j+1 ≤ i from hj)
  change V.extensionDegree i ∈ (V.stage (j+1)).banned
  rw [V.next_eq j]
  exact Finset.mem_union_right _ h

/-- Construct the history. Local geometry prepares the balanced ring and a
nonempty open, proves the four-parameter count on the finite point labels,
and propagates the invariant through selected components. The selector chooses
the next constant field along with the cubic. -/
theorem exists_history_with [IsAlgClosed U] [Countable U]
    (Q : (i : ℕ) → State p S i → Type*)
    (record : ∀ i (Z : State p S i) (job : Option U), Choice Z u job → Prop)
    (Z₀ : State p S 0) (q₀ : Q 0 Z₀)
    (prepare : ∀ i (Z : State p S i), Q i Z → ∀ job : Option U,
      (∀ w, job = some w → eligible i Z w) → ∃ B : Plan Z u job,
        UniformEntin B.data.P Z.k B.data.weights.m B.data.weights.n ∧
        ∀ y : Selected B.data B.openPolynomial, let Y : Choice Z u job := ⟨B,y⟩
          Y.Lifts ∧ record i Z job Y ∧ Nonempty (Q (i+1) Y.next)) :
    ∃ V : History u eligible, V.stage 0 = Z₀ ∧
      (∀ i, Nonempty (Q i (V.stage i))) ∧ ∀ i, record i (V.stage i) (V.job i) (V.choice i) := by
  let X (i : ℕ) := (Z : State p S i) × Q i Z
  let allowed (i : ℕ) (x : X i) := eligible i x.1
  let A (i : ℕ) (x : X i) (job : Option U) :=
    (Y : Choice x.1 u job) × { _q : Q (i+1) Y.next // Y.Lifts ∧ record i x.1 job Y }
  let next (i : ℕ) (x : X i) (job : Option U) (Y : A i x job) : X (i+1) := ⟨Y.1.next,Y.2.1⟩
  obtain ⟨V,h0⟩ := FairMixedSchedule.exists_history allowed A next (⟨Z₀,q₀⟩ : X 0) (by
    intro i x job valid
    obtain ⟨B,hcount,good⟩ := prepare i x.1 x.2 job valid
    obtain ⟨y⟩ := select B.data B.openPolynomial B.open_ne hcount
    exact ⟨⟨⟨B,y⟩,⟨(good y).2.2.some,(good y).1,(good y).2.1⟩⟩⟩)
  exact ⟨⟨fun i => (V.state i).1,V.job,fun i => (V.action i).1,
    fun i => congrArg Sigma.fst (V.next_eq i),fun i => (V.action i).2.2.1,
    V.eligible_at,V.unique,V.fair⟩,congrArg Sigma.fst h0,fun i => ⟨(V.state i).2⟩,fun i => (V.action i).2.2.2⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
