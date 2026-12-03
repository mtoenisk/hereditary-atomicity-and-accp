import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Option

/-! # A fair single-use job schedule with dependent local transitions -/

noncomputable section
open scoped Classical

namespace HereditaryAtomicity.PrimeCounterexample.FairMixedSchedule

variable {W : Type*} {X : ℕ → Type*} (eligible : (i : ℕ) → X i → W → Prop)
    (A : (i : ℕ) → X i → Option W → Type*)
    (next : ∀ i x job, A i x job → X (i+1))

/-- The entire chosen action remains available at its own stage. -/
structure History where
  state : (i : ℕ) → X i
  job : ℕ → Option W
  action : ∀ i, A i (state i) (job i)
  next_eq : ∀ i, state (i+1) = next i (state i) (job i) (action i)
  eligible_at : ∀ i w, job i = some w → eligible i (state i) w
  unique : ∀ i j w, job i = some w → job j = some w → i=j
  fair : ∀ w, (∃ j, ∀ i ≥ j, eligible i (state i) w) → ∃ i, job i = some w

/-- Persistently eligible requests are each served once. The local step
chooses its own auxiliary data and its next state; a dependent invariant
can be included in the state or in the action. -/
theorem exists_history [Nonempty W] [Countable W] (x₀ : X 0)
    (extend : ∀ i x (job : Option W), (∀ w, job = some w → eligible i x w) → Nonempty (A i x job)) :
    ∃ V : History eligible A next, V.state 0 = x₀ := by
  let := Encodable.ofCountable W
  let candidate (n : ℕ) : W := (Encodable.decode (α := W) (Nat.unpair n).2).getD (Classical.choice inferInstance)
  let req (i : ℕ) (x : X i × Finset W) := if eligible i x.1 (candidate i) ∧ candidate i ∉ x.2
    then some (candidate i) else none
  have requested (i : ℕ) (x : X i × Finset W) {w : W} (h : req i x = some w) :
      eligible i x.1 w ∧ w ∉ x.2 := by
    unfold req at h
    split at h
    · next he => cases h; exact he
    · cases h
  let get (i : ℕ) (x : X i × Finset W) := (extend i x.1 (req i x) (fun _ h => (requested i x h).1)).some
  let x : (n : ℕ) → X n × Finset W := fun n => Nat.rec (motive := fun j => X j × Finset W) (x₀,∅)
    (fun i a => (next i a.1 (req i a) (get i a),a.2 ∪ (req i a).toFinset)) n
  let job (i : ℕ) := req i (x i)
  have book (i : ℕ) : (x (i+1)).2 = (x i).2 ∪ (job i).toFinset := rfl
  have past (i : ℕ) (w : W) : w ∈ (x i).2 ↔ ∃ j < i, job j = some w := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      rw [book,Finset.mem_union,ih,Option.mem_toFinset]
      constructor
      · rintro (⟨j,hj,hw⟩ | hw)
        · exact ⟨j,by omega,hw⟩
        · exact ⟨i,by omega,hw⟩
      · rintro ⟨j,hj,hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Or.inl ⟨j,h,hw⟩
        · exact Or.inr hw
  have no_later {i j : ℕ} {w : W} (h : i<j) (hi : job i=some w) (hj : job j=some w) : False :=
    (requested j (x j) hj).2 ((past j w).mpr ⟨i,h,hi⟩)
  refine ⟨⟨fun i => (x i).1,job,fun i => get i (x i),fun _ => rfl,
    fun i _ h => (requested i (x i) h).1,
    fun _ _ _ hi hj => le_antisymm (le_of_not_gt fun h => no_later h hj hi)
      (le_of_not_gt fun h => no_later h hi hj),?_⟩,rfl⟩
  rintro w ⟨j,hj⟩
  let n := Nat.pair j (Encodable.encode w)
  have hidx : candidate n = w := by simp [candidate,n]
  by_cases h : w ∈ (x n).2
  · obtain ⟨i,_,hi⟩ := (past ..).mp h
    exact ⟨i,hi⟩
  · exact ⟨n,by simp [job,req,hidx,h,hj n (Nat.left_le_pair ..)]⟩

end HereditaryAtomicity.PrimeCounterexample.FairMixedSchedule
