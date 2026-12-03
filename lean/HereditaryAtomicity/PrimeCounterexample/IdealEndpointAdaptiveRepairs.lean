import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRepair

/-! # Marked arithmetic rounds interleaved with finite repairs

The same chosen ratio divides the old marked ideal in the final union, even
when a balanced cover follows the ordinary round. All previous splitting
fields keep their degree reservations throughout these refinements.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Module Filter MixedAdaptiveTower MixedRoundPreparation MixedConstantChoice MixedSpecialization
open scoped Classical nonZeroDivisors

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {ℓ s i : ℕ} {u : Fin s → S}

/-- A finite repair extends the divided ideal and retains its actual endpoint. -/
def Stage.after (Z : Stage p S ℓ i) (hℓ : 0 < ℓ) (P : Refinement Z.base) : Stage p S ℓ i where
  base := P.enlarge
  J := Z.J.map (Subring.inclusion P.inc)
  power := by
    change (Z.J.map (Subring.inclusion P.inc))^ℓ = Ideal.span {(Subring.inclusion P.inc) Z.base.endpoint}
    rw [← Ideal.map_pow, Z.power, Ideal.map_span, Set.image_singleton]
  invertible := IdealEndpointUnion.invertible_map_of_principal_pow _ _ hℓ.ne'
    (fun h => Z.base.nonzero (congrArg Subtype.val h)) Z.power

@[simp] theorem Stage.after_identity (Z : Stage p S ℓ i) (hℓ : 0 < ℓ) :
    Z.after hℓ (Refinement.identity Z.base) = Z := by
  cases Z with
  | mk b J hP hI =>
    cases b
    unfold Stage.after Refinement.identity Refinement.enlarge
    congr 1
    exact Ideal.map_id J

/-- A marked run records the actual chosen ordinary component and the
intervening inclusion, together with the original finite list at each round. -/
structure Run (p : ℕ) [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} (u : Fin s → S) {ℓ : ℕ} (hℓ : 0 < ℓ) where
  state : (i : ℕ) → Stage p S ℓ i
  round : ∀ i, Round (state i) u
  post : ∀ i, Refinement (round i).selected.next.base
  next_eq : ∀ i, state (i+1) = (round i).selected.next.after hℓ (post i)

variable {hℓ : 0 < ℓ}

namespace Run

variable (V : Run p u hℓ)

def ring (i : ℕ) : Subring U := (V.state i).base.A

theorem ordinary_le_next (i : ℕ) : (V.round i).selected.A ≤ V.ring (i+1) := by
  unfold ring
  rw [V.next_eq i]
  exact (V.post i).inc

theorem increasing : Monotone V.ring := monotone_nat_of_le_succ fun i =>
  (V.round i).selected.inc.trans (V.ordinary_le_next i)

def unionRing : Subring U := ⨆ i, V.ring i

def intoUnion (i : ℕ) : V.ring i →+* V.unionRing := Subring.inclusion (le_iSup _ i)

def ordinaryIntoUnion (i : ℕ) : (V.round i).selected.A →+* V.unionRing :=
  Subring.inclusion ((V.ordinary_le_next i).trans (le_iSup _ (i+1)))

def residual (i : ℕ) : Ideal V.unionRing := (V.state i).J.map (V.intoUnion i)

def ratio (i : ℕ) : V.unionRing := V.ordinaryIntoUnion i (V.round i).selected.y

theorem ratio_ne_zero (i : ℕ) : V.ratio i ≠ 0 := fun e =>
  (V.round i).selected.y_ne (congrArg Subtype.val e)

private theorem residual_next (i : ℕ) :
    V.residual (i+1) = (V.round i).selected.J'.map (V.ordinaryIntoUnion i) := by
  have substitute (Z : Stage p S ℓ (i+1)) (e : Z = (V.round i).selected.next.after hℓ (V.post i))
      (less : Z.base.A ≤ V.unionRing) :
      Z.J.map (Subring.inclusion less) = (V.round i).selected.J'.map (V.ordinaryIntoUnion i) := by
    subst Z
    exact Ideal.map_map (I := (V.round i).selected.J') (Subring.inclusion (V.post i).inc) (Subring.inclusion less)
  exact substitute (V.state (i+1)) (V.next_eq i) (le_iSup V.ring (i+1))

/-- The recurrence in the single union includes both finite inclusions. -/
theorem residual_step (i : ℕ) :
    Ideal.span {V.ratio i} * V.residual (i+1) = V.residual i := by
  have h := congrArg (Ideal.map (V.ordinaryIntoUnion i)) (V.round i).selected.recurrence
  rw [Ideal.map_map, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at h
  rw [V.residual_next i]
  exact h.symm

theorem residual_prefix (N : ℕ) :
    Ideal.span {∏ i ∈ Finset.range N, V.ratio i} * V.residual N = V.residual 0 :=
  IdealEndpointPair.ideal_eq_prefix V.residual V.ratio V.residual_step N

theorem squarefree_dvd (I : Finset ℕ) {z : V.unionRing} (hz : z ∈ V.residual 0) :
    (∏ i ∈ I, V.ratio i) ∣ z :=
  IdealEndpointPair.squarefree_prod_dvd V.residual V.ratio V.residual_step I hz

def extensionDegree (i : ℕ) := finrank (V.state i).base.k (V.round i).selected.K

def reservationDegree (i : ℕ) := finrank (V.round i).selected.K
  (reserve (V.round i).B.P (V.round i).selected.K (V.round i).selected.coeff
    (V.round i).B.weights.m (V.round i).B.weights.n)

theorem bans_increasing : Monotone fun i => (V.state i).base.banned := monotone_nat_of_le_succ fun i => by
  rw [V.next_eq i]
  exact Finset.subset_union_left

theorem reserved {j i : ℕ} (hj : j < i) :
    (V.extensionDegree i).Prime ∧ V.extensionDegree i ∉ (V.reservationDegree j).primeFactors := by
  refine ⟨(V.round i).selected.prime,?_⟩
  intro h
  apply (V.round i).selected.allowed
  apply V.bans_increasing (show j+1 ≤ i from hj)
  change _ ∈ (V.state (j+1)).base.banned
  rw [V.next_eq j]
  exact Finset.mem_union_right _ h

theorem constants_increasing : Monotone fun i => (V.state i).base.k := monotone_nat_of_le_succ fun i => by
  rw [V.next_eq i]
  intro z hz
  exact (V.round i).selected.K.algebraMap_mem ⟨z,hz⟩

theorem period_dvd {j i : ℕ} (h : j ≤ i) : (V.state j).base.period ∣ (V.state i).base.period := by
  induction i,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih =>
    rw [V.next_eq n]
    exact ih.trans (Nat.dvd_lcm_left ..)

theorem congr_registered {j i : ℕ} (h : j < i) :
    V.extensionDegree i ≡ 1 [MOD V.reservationDegree j] := by
  apply (V.round i).selected.past_period.of_dvd
  apply Dvd.dvd.trans _ (V.period_dvd (show j+1 ≤ i from h))
  rw [V.next_eq j]
  exact Nat.dvd_lcm_right ..

end Run

/-- Advance with an arbitrary geometric invariant. The arithmetic choices take
place after the finite list, Newton exponents, and nonzero open have been fixed.
An eligible job is served once, and its successful refinement retains the invariant. -/
theorem exists_fair_run [IsAlgClosed U] [Countable U] (hℓ : 0 < ℓ)
    (Q : ∀ i, Stage p S ℓ i → Type*) (start : Stage p S ℓ 0) (v₀ : Q 0 start)
    (eligible : ∀ i, Stage p S ℓ i → U → Prop)
    (accept : ∀ i (Z : Stage p S ℓ i), Q i Z → Round Z u → Prop)
    (served : ∀ i (Z : Stage p S ℓ i) (R : Round Z u), U → Refinement R.selected.next.base → Prop)
    (prepare : ∀ i (Z : Stage p S ℓ i) (v : Q i Z),
      ∃ (B : Prepared Z.base u) (q : ℕ) (H : MvPolynomial (Fin 4) (ConstantClosure p)),
        B.weights.m = ℓ*q ∧ IdealEndpointTaggedSpecialization.labelPeriod B.P Z.base.k ∣ q ∧ H ≠ 0 ∧
        UniformEntin B.P Z.base.k B.weights.m B.weights.n ∧
        ∀ Y : Selected Z B q H, accept i Z v ⟨B,q,H,Y⟩ ∧ Nonempty (Q (i+1) Y.next))
    (repair : ∀ i (Z : Stage p S ℓ i) (v : Q i Z) (R : Round Z u), accept i Z v R →
      ∀ z, eligible i Z z → ∃ P : Refinement R.selected.next.base, served i Z R z P ∧
        Nonempty (Q (i+1) (R.selected.next.after hℓ P))) :
    ∃ (V : Run p u hℓ) (v : ∀ i, Q i (V.state i)) (job : ℕ → Option U),
      V.state 0 = start ∧ (∀ i, accept i (V.state i) (v i) (V.round i)) ∧
      (∀ i z, job i = some z → served i (V.state i) (V.round i) z (V.post i)) ∧
      (∀ i z, job i = some z → eligible i (V.state i) z) ∧
      (∀ i j z, job i = some z → job j = some z → i=j) ∧
      ∀ z, (∃ j, ∀ i ≥ j, eligible i (V.state i) z) → ∃ i, job i = some z := by
  let X (i : ℕ) := (Z : Stage p S ℓ i) × Q i Z
  let ok (i : ℕ) (x : X i) := eligible i x.1
  let act (i : ℕ) (x : X i) (job : Option U) :=
    (R : Round x.1 u) × (P : Refinement R.selected.next.base) ×
      {v : Q (i+1) (R.selected.next.after hℓ P) // accept i x.1 x.2 R ∧
        ∀ z, job=some z → served i x.1 R z P}
  let next (i : ℕ) (x : X i) (job : Option U) (c : act i x job) : X (i+1) :=
    ⟨c.1.selected.next.after hℓ c.2.1,c.2.2.val⟩
  obtain ⟨T,h₀⟩ := FairMixedSchedule.exists_history ok act next (⟨start,v₀⟩ : X 0) (by
    intro i x job valid
    obtain ⟨B,q,H,hm,ht,hH,hc,hY⟩ := prepare i x.1 x.2
    obtain ⟨Y⟩ := select x.1 B q H hℓ hm ht hH hc
    obtain ⟨good,hv⟩ := hY Y
    cases job with
    | none =>
      refine ⟨⟨⟨B,q,H,Y⟩,Refinement.identity _,⟨?_,good,by simp⟩⟩⟩
      simpa using hv.some
    | some z =>
      obtain ⟨P,hP,hq⟩ := repair i x.1 x.2 ⟨B,q,H,Y⟩ good z (valid z rfl)
      exact ⟨⟨⟨B,q,H,Y⟩,P,⟨hq.some,good,fun v he => (Option.some.inj he) ▸ hP⟩⟩⟩)
  let V : Run p u hℓ := ⟨fun i => (T.state i).1,fun i => (T.action i).1,
    fun i => (T.action i).2.1,fun i => congrArg Sigma.fst (T.next_eq i)⟩
  exact ⟨V,fun i => (T.state i).2,T.job,congrArg Sigma.fst h₀,fun i => (T.action i).2.2.property.1,
    fun i => (T.action i).2.2.property.2,T.eligible_at,T.unique,T.fair⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
