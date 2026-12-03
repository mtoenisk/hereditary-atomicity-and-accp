import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps
import HereditaryAtomicity.PrimeCounterexample.MixedResidueTower
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFloors
import HereditaryAtomicity.PrimeCounterexample.MixedDimension

/-! # A fair alternating schedule over the mixed constant tower

An ordinary step is performed at every round. A persistent eligible input
is split once, irrespective of how many later affine stages contain it.
The prime degree of each extension of constants avoids every reservation
made so far, including reservations of the current round.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open CharTwoCounterexample Factorization

variable {Ω F : Type*} [Field Ω] [Field F] [IsAlgClosed F]

/-- Primitive means primitive in the actual fraction field of the affine
stage. The common overfield used to embed the stages can be perfect. -/
def Eligible (p : ℕ) (A : Stage Ω) (size : A.ring → ℝ) (w : Ω) : Prop :=
  ∃ a : A.ring, (a : Ω) = w ∧ 5 ≤ size a ∧
    ∀ z : FractionRing A.ring, z^p ≠ algebraMap A.ring _ a

/-- Ordinary update after the possible balanced preparation. -/
def Round (F : Type*) [Field F] (p : ℕ) (n : ℕ) (A : Stage Ω) (request : Option Ω) (B : Stage Ω) : Prop :=
  ∃ (P : Stage Ω) (h : Preparation A P), Ordinary F P B (decide (n % 2 = 1)) ∧
    ∀ w, request = some w → Children F p A P h.le w

theorem Round.ordinary {p n : ℕ} {A B : Stage Ω} {q : Option Ω} (h : Round F p n A q B) :
    Ordinary F A B (decide (n % 2 = 1)) := by
  obtain ⟨_,hA,hB,_⟩ := h
  exact hA.ordinary hB

/-- The actual schedule, with no repeat jobs and both arithmetic and geometric
requirements recorded on the same rounds. -/
structure Run {k : Type*} [Field k] {σ : Type*} (field : σ → IntermediateField k (AlgebraicClosure k))
    (view : σ → Stage Ω) (eligible : σ → Ω → Prop) (p : ℕ) (F : Type*) [Field F] where
  stage : ℕ → σ
  job : ℕ → Option Ω
  constants : Monotone (field ∘ stage)
  round : ∀ n, Round F p n (view (stage n)) (job n) (view (stage (n+1)))
  eligible_at_split : ∀ i w, job i = some w → eligible (stage i) w
  unique : ∀ i j w, job i = some w → job j = some w → i = j
  fair : ∀ w, (∃ j, ∀ i ≥ j, eligible (stage i) w) → ∃ i, job i = some w

omit [IsAlgClosed F] in
/-- Iterate local prepared ordinary choices while tracking every earlier forbidden
prime and every earlier split. Local size, residue, collision and boundary constraints
can be included in the enriched state and in the round-specific predicate `valid`. -/
theorem exists_run {k σ : Type*} [Field k] [Finite k] [Countable Ω]
    (field : σ → IntermediateField k (AlgebraicClosure k)) (hfinite : ∀ s, FiniteDimensional k (field s))
    (view : σ → Stage Ω) (eligible : σ → Ω → Prop) (p : ℕ)
    (s₀ : σ) (reserve : ℕ → σ → Option Ω → Finset ℕ) (bound period : ℕ → σ → Option Ω → ℕ)
    (hp : ∀ n s w, period n s w ≠ 0) (valid : ℕ → σ → Option Ω → σ → Prop)
    (extend : ∀ n s (w : Option Ω), (∀ x, w = some x → eligible s x) →
      ∀ B : IntermediateField k (AlgebraicClosure k), FiniteDimensional k B →
      ∀ h : field s ≤ B, let q := relativeDegree h
        bound n s w < q → q.Prime → q ≡ 1 [MOD period n s w] → q ∉ reserve n s w →
          ∃ u, field u = B ∧ Round F p n (view s) w (view u) ∧ valid n s w u) :
    ∃ T : Run field view eligible p F, T.stage 0 = s₀ ∧ ∀ i,
      valid i (T.stage i) (T.job i) (T.stage (i+1)) ∧
      let q := relativeDegree (T.constants (Nat.le_succ i))
      bound i (T.stage i) (T.job i) < q ∧ q.Prime ∧ q ≡ 1 [MOD period i (T.stage i) (T.job i)] ∧
        ∀ j ≤ i, q ∉ reserve j (T.stage j) (T.job j) := by
  classical
  let := Encodable.ofCountable Ω
  let candidate (n : ℕ) : Ω := (Encodable.decode (α := Ω) (Nat.unpair n).2).getD 0
  let X := σ × Finset Ω
  let req (n : ℕ) (x : X) : Option Ω :=
    if eligible x.1 (candidate n) ∧ candidate n ∉ x.2 then some (candidate n) else none
  have request (n : ℕ) (x : X) (w : Ω) (h : req n x = some w) :
      w = candidate n ∧ eligible x.1 w ∧ w ∉ x.2 := by
    unfold req at h
    split at h
    · next he => cases h; exact ⟨rfl,he⟩
    · cases h
  let field' (x : X) := field x.1
  let update (n : ℕ) (x y : X) := y.2 = x.2 ∪ (req n x).toFinset ∧
    Round F p n (view x.1) (req n x) (view y.1) ∧ valid n x.1 (req n x) y.1
  obtain ⟨state,hmono,hseed,hstep⟩ := MixedSpecialization.exists_adaptive_constant_tower field'
    (fun x => hfinite x.1) (s₀, ∅)
    (fun n x => reserve n x.1 (req n x)) (fun n x => bound n x.1 (req n x))
    (fun n x => period n x.1 (req n x)) (fun n x => hp n x.1 _) update (by
      intro n x B hB hi q hlarge hprime hcong hgood
      obtain ⟨u,hu,ho,hv⟩ := extend n x.1 (req n x) (fun w h => (request n x w h).2.1)
        B hB hi hlarge hprime hcong hgood
      exact ⟨(u, x.2 ∪ (req n x).toFinset), hu, rfl, ho, hv⟩)
  let job (n : ℕ) := req n (state n)
  have book (n : ℕ) : (state (n+1)).2 = (state n).2 ∪ (job n).toFinset := (hstep n).1.1
  have past (n : ℕ) (w : Ω) : w ∈ (state n).2 ↔ ∃ j < n, job j = some w := by
    induction n with
    | zero => simp [hseed]
    | succ n ih =>
      rw [book, Finset.mem_union, ih, Option.mem_toFinset]
      constructor
      · rintro (⟨j,hj,hw⟩ | hw)
        · exact ⟨j,by omega,hw⟩
        · exact ⟨n,by omega,hw⟩
      · rintro ⟨j,hj,hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Or.inl ⟨j,h,hw⟩
        · exact Or.inr hw
  have no_later {i j : ℕ} {w : Ω} (h : i < j) (hi : job i = some w) (hj : job j = some w) : False :=
    (request j (state j) _ hj).2.2 ((past ..).mpr ⟨i,h,hi⟩)
  refine ⟨⟨fun n => (state n).1,job,hmono,fun n => (hstep n).1.2.1,
    fun i w h => (request i _ w h).2.1,fun i j w hi hj =>
      le_antisymm (le_of_not_gt fun h => no_later h hj hi) (le_of_not_gt fun h => no_later h hi hj),?_⟩,
    congrArg Prod.fst hseed, fun i => ⟨(hstep i).1.2.2, (hstep i).2⟩⟩
  rintro w ⟨j,hj⟩
  let n := Nat.pair j (Encodable.encode w)
  have hidx : candidate n = w := by simp [candidate,n]
  by_cases h : w ∈ (state n).2
  · obtain ⟨i,_,hi⟩ := (past ..).mp h
    exact ⟨i,hi⟩
  · have hv := hj n (Nat.left_le_pair ..)
    exact ⟨n, by simp [job,req,hidx,h,hv]⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
