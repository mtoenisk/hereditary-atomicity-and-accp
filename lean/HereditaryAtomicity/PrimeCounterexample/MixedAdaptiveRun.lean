import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

/-! # Infinite mixed arithmetic run

The policy for a geometric exceptional equation can depend on all verified
invariants of the old state. No choices on a future state are required.
The default policy produces an arithmetic run from the finite-field estimate
alone. Cumulative exclusions protect a registered field at every later round.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open IntermediateField Module Filter
open scoped Classical
open MixedRoundPreparation MixedConstantChoice MixedSpecialization

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U}
variable {s : ℕ} (u : Fin s → S) {ρ : Type*} [Fintype ρ] (a : ρ → S)
variable (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

/-- Certified arithmetic choices at round i, including the exact old point
list. Each step carries the numerical estimate only for this list. -/
structure Round {i : ℕ} (Z : State p S i) where
  prep : Prepared Z u
  list_eq : prep.J = baseLabels a ha Z prep.request
  H : MvPolynomial (Fin 4) (ConstantClosure p)
  nonzero : H ≠ 0
  chosen : Selected prep H

/-- A geometric invariant is propagated by facts true for every realization
off the specified open. It may include normality, smoothness, or the marked
divisor and boundary data needed to compute the next request. -/
structure Policy (Q : (i : ℕ) → State p S i → Type*) where
  request : ∀ i (Z : State p S i), Q i Z → Tags Z.A → Requests Z
  ready : ∀ i (Z : State p S i), Q i Z → Prepared Z u → Prop
  prepare : ∀ i (Z : State p S i) (v : Q i Z), ∃ B : Prepared Z u,
    B.request = request i Z v B.T ∧ B.J = baseLabels a ha Z B.request ∧ ready i Z v B
  openEq : ∀ i (Z : State p S i), (v : Q i Z) → (B : Prepared Z u) → ready i Z v B → {h : MvPolynomial (Fin 4) (ConstantClosure p) // h ≠ 0}
  propagate : ∀ i (Z : State p S i) (v : Q i Z) (B : Prepared Z u),
    B.request = request i Z v B.T → B.J = baseLabels a ha Z B.request →
    ∀ good : ready i Z v B, ∀ Y : Selected B (openEq i Z v B good).val, Q (i+1) Y.next

/-- A finite-field inequality on the correctly scheduled finite affine data.
It never quantifies over successor rings or infinite towers. -/
def Count (Q : (i : ℕ) → State p S i → Type*) (G : Policy u a ha Q) : Prop :=
  ∀ i (Z : State p S i) (v : Q i Z) (B : Prepared Z u),
    B.request = G.request i Z v B.T → B.J = baseLabels a ha Z B.request → G.ready i Z v B →
    UniformEntin B.P Z.k B.weights.m B.weights.n

variable {Q : (i : ℕ) → State p S i → Type*} {u a ha}

structure GoodRound (G : Policy u a ha Q) {i : ℕ} (Z : State p S i) (v : Q i Z) where
  round : Round u a ha Z
  requested : round.prep.request = G.request i Z v round.prep.T
  ready : G.ready i Z v round.prep
  open_eq : round.H = (G.openEq i Z v round.prep ready).val
  successor : Q (i+1) round.chosen.next

theorem next_round [IsAlgClosed U] (G : Policy u a ha Q) (count : Count u a ha Q G)
    (i : ℕ) (Z : State p S i) (v : Q i Z) : Nonempty (GoodRound G Z v) := by
  obtain ⟨B,hr,hl,good⟩ := G.prepare i Z v
  let H := G.openEq i Z v B good
  obtain ⟨Y⟩ := select B H.val H.property (count i Z v B hr hl good)
  exact ⟨⟨⟨B,hl,H.val,H.property,Y⟩,hr,good,rfl,G.propagate i Z v B hr hl good Y⟩⟩

/-- A finite intervening ring, for example a balanced repair. It keeps the
chosen constants, endpoint, and all reservation and transverse data. -/
structure Refinement {i : ℕ} (Z : State p S i) where
  ring : Subring U
  inc : Z.A ≤ ring
  finite : (Subring.inclusion inc).Finite

def Refinement.enlarge {i : ℕ} {Z : State p S i} (P : Refinement Z) : State p S i :=
  { Z with
    A := P.ring
    inc := Z.inc.trans P.inc
    finiteA := P.finite.comp Z.finiteA
    constants := fun z => P.inc (Z.constants z)
    endpoint := Subring.inclusion P.inc Z.endpoint
    nonzero := Z.nonzero }

def Refinement.identity {i : ℕ} (Z : State p S i) : Refinement Z :=
  ⟨Z.A,le_rfl,RingHom.Finite.of_surjective _ Function.surjective_id⟩

@[simp] theorem Refinement.enlarge_id {i : ℕ} (Z : State p S i) :
    (Refinement.identity Z).enlarge = Z := by cases Z; rfl

/-- The seed and a policy determine an infinite sequence of actual embedded
finite rings, with the selected cubic and ratio surviving in the same system. -/
structure Run where
  state : (i : ℕ) → State p S i
  round : ∀ i, Round u a ha (state i)
  post : ∀ i, Refinement (round i).chosen.next
  next_eq : ∀ i, state (i+1) = (post i).enlarge

/-- The chosen ring and every datum needed to read its geometric policy
after the recursion has finished. -/
structure CertifiedRun (G : Policy u a ha Q) extends toRun : Run (p := p) (u := u) (a := a) (ha := ha) where
  witness : ∀ i, Q i (state i)
  requested : ∀ i, (round i).prep.request = G.request i (state i) (witness i) (round i).prep.T
  ready : ∀ i, G.ready i (state i) (witness i) (round i).prep
  open_eq : ∀ i, (round i).H = (G.openEq i (state i) (witness i) (round i).prep (ready i)).val

def chooseCertified [IsAlgClosed U] (G : Policy u a ha Q) (count : Count u a ha Q G) (Z₀ : State p S 0) (v₀ : Q 0 Z₀) :
    {V : CertifiedRun G // V.state 0 = Z₀} := by
  let step (i : ℕ) (z : (Z : State p S i) × Q i Z) := (next_round G count i z.1 z.2).some
  let seq : (i : ℕ) → (Z : State p S i) × Q i Z := fun i => Nat.rec
    (motive := fun j => (Z : State p S j) × Q j Z) ⟨Z₀,v₀⟩
    (fun j z => ⟨(step j z).round.chosen.next,(step j z).successor⟩) i
  exact ⟨⟨⟨fun i => (seq i).1,fun i => (step i (seq i)).round,
    fun i => Refinement.identity (step i (seq i)).round.chosen.next,
    fun i => (Refinement.enlarge_id _).symm⟩,
    fun i => (seq i).2,fun i => (step i (seq i)).requested,
    fun i => (step i (seq i)).ready,fun i => (step i (seq i)).open_eq⟩,rfl⟩

def chooseRun [IsAlgClosed U] (G : Policy u a ha Q) (count : Count u a ha Q G) (Z₀ : State p S 0) (v₀ : Q 0 Z₀) :
    {V : Run (p := p) (u := u) (a := a) (ha := ha) // V.state 0 = Z₀ ∧ ∀ i, Nonempty (Q i (V.state i))} :=
  let V := chooseCertified G count Z₀ v₀
  ⟨V.val.toRun,V.property,fun i => ⟨V.val.witness i⟩⟩

variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

namespace Run

def ring (i : ℕ) := (V.state i).A
def constants (i : ℕ) := (V.state i).k
def extensionDegree (i : ℕ) := finrank (V.state i).k (V.round i).chosen.K
def reservationDegree (i : ℕ) := (V.round i).chosen.reserved

theorem increasing : Monotone V.ring := monotone_nat_of_le_succ fun i => by
  change (V.state i).A ≤ (V.state (i+1)).A
  rw [V.next_eq i]
  exact (V.round i).chosen.inc.trans (V.post i).inc

private theorem finite_of_eq {A B C : Subring U} {h : A ≤ B} {j : A ≤ C} (eq : B = C)
    (hf : (Subring.inclusion h).Finite) : (Subring.inclusion j).Finite := by
  subst C
  exact hf

theorem finite_step (i : ℕ) :
    (Subring.inclusion (V.increasing (Nat.le_succ i))).Finite :=
  finite_of_eq (h := (V.round i).chosen.inc.trans (V.post i).inc) (congrArg State.A (V.next_eq i)).symm ((V.post i).finite.comp (V.round i).chosen.finiteA)

theorem constants_increasing : Monotone V.constants := monotone_nat_of_le_succ fun i => by
  change (V.state i).k ≤ (V.state (i+1)).k
  rw [V.next_eq i]
  intro x hx
  exact (V.round i).chosen.K.algebraMap_mem ⟨x,hx⟩

theorem bans_increasing : Monotone fun i => (V.state i).banned := monotone_nat_of_le_succ fun i => by
  rw [V.next_eq i]
  exact Finset.subset_union_left

theorem reserved (j i : ℕ) (hj : j < i) :
    (V.extensionDegree i).Prime ∧ V.extensionDegree i ∉ (V.reservationDegree j).primeFactors := by
  refine ⟨(V.round i).chosen.prime,?_⟩
  intro h
  apply (V.round i).chosen.allowed
  apply V.bans_increasing (show j+1 ≤ i from hj)
  change _ ∈ (V.state (j+1)).banned
  rw [V.next_eq j]
  exact Finset.mem_union_right _ h

theorem period_dvd {j i : ℕ} (h : j ≤ i) : (V.state j).period ∣ (V.state i).period := by
  induction i,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih =>
    rw [V.next_eq n]
    exact ih.trans (Nat.dvd_lcm_left ..)

/-- Every later extension degree lies in the identity congruence class
for each complete splitting field already registered. -/
theorem congr_registered {j i : ℕ} (h : j < i) :
    V.extensionDegree i ≡ 1 [MOD V.reservationDegree j] := by
  apply (V.round i).chosen.past_period.of_dvd
  apply dvd_trans _ (V.period_dvd (show j+1 ≤ i from h))
  rw [V.next_eq j]
  exact Nat.dvd_lcm_right ..

def unionRing := ⨆ i, V.ring i

def intoUnion (i : ℕ) : V.ring i →+* V.unionRing := Subring.inclusion (le_iSup _ i)

def seedIntoUnion : S →+* V.unionRing :=
  (V.intoUnion 0).comp (Subring.inclusion (V.state 0).inc)

/-- Every point of the actual union restricts to a protected point on all
sufficiently late finite stages. -/
theorem eventually_marked (f : V.unionRing →+* (ConstantClosure p)) :
    ∀ᶠ i in atTop, f.comp (V.intoUnion i) ∈ (V.round i).prep.J := by
  have h := (Filter.eventually_all.mpr (fun l : ρ =>
    MixedPoints.eventually_mem_seedValues p (f (V.seedIntoUnion (a l)))))
  filter_upwards [h] with i hi
  rw [(V.round i).list_eq]
  apply Finset.mem_union_left
  exact (finite_marks p (V.state i).inc (V.state i).finiteA a ha i).mem_toFinset.mpr hi

end Run

/-- The arithmetic run requires only the numerical finite-field theorem.
Independent geometric open choices can be plugged into the same construction. -/
def basicPolicy [Algebra.FiniteType ℤ S] (r : ∀ i (Z : State p S i), Tags Z.A → Requests Z)
    (op : ∀ i (Z : State p S i), Prepared Z u → {h : MvPolynomial (Fin 4) (ConstantClosure p) // h ≠ 0}) :
    Policy (p := p) u a ha (fun _ _ => PUnit) where
  request i Z _ := r i Z
  ready _ _ _ _ := True
  prepare i Z _ := by
    obtain ⟨B,hr,hl⟩ := prepare a ha u Z (r i Z)
    exact ⟨B,hr,hl,trivial⟩
  openEq i Z _ B _ := op i Z B
  propagate _ _ _ _ _ _ _ _ := PUnit.unit

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
