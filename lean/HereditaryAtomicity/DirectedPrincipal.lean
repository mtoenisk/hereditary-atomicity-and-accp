import Factorization.PrincipalIdeals
import Mathlib.RingTheory.Ideal.Operations

/-!
# Directed-principal idempotent ideals

Directedness refers to finite subsets and actual principal ideals of the source.
The square-divisible sequences and the ideal they generate are literal source
objects. No flatness or atomicity hypothesis is substituted for directedness.
-/

noncomputable section
namespace HereditaryAtomicity

variable {R : Type*} [CommRing R]

/-- Every finite subset has a nonzero principal divisor inside the ideal. -/
def IsDirectedPrincipal (I : Ideal R) : Prop :=
  ∀ s : Finset R, (∀ x ∈ s, x ∈ I) →
    ∃ b ∈ I, b ≠ 0 ∧ ∀ x ∈ s, b ∣ x

/-- An actual sequence of nonzero nonunits with successive square divisibilities. -/
structure IsSquareDivisibleSequence (a : ℕ → R) : Prop where
  ne_zero : ∀ n, a n ≠ 0
  not_isUnit : ∀ n, ¬ IsUnit (a n)
  square_dvd : ∀ n, a (n+1)^2 ∣ a n

/-- Every member of the square of a directed-principal ideal has a square
principal divisor belonging to that ideal. -/
theorem IsDirectedPrincipal.exists_square_dvd {I : Ideal R}
    (hI : IsDirectedPrincipal I) {x : R} (hx : x ∈ I * I) :
    ∃ b ∈ I, b ≠ 0 ∧ b^2 ∣ x := by
  classical
  refine Submodule.mul_induction_on (C := fun y => ∃ b ∈ I, b ≠ 0 ∧ b^2 ∣ y) hx ?_ ?_
  · intro u hu v hv
    obtain ⟨b, hb, hb0, hd⟩ := hI {u,v} (by simpa using And.intro hu hv)
    refine ⟨b, hb, hb0, ?_⟩
    simpa only [pow_two] using mul_dvd_mul (hd u (by simp)) (hd v (by simp))
  · intro u v hu hv
    obtain ⟨b, hb, hb0, hbu⟩ := hu
    obtain ⟨d, hd, hd0, hdv⟩ := hv
    obtain ⟨e, he, he0, hed⟩ := hI {b,d} (by simpa using And.intro hb hd)
    refine ⟨e, he, he0, dvd_add ?_ ?_⟩
    · exact (pow_dvd_pow_of_dvd (hed b (by simp)) 2).trans hbu
    · exact (pow_dvd_pow_of_dvd (hed d (by simp)) 2).trans hdv

/-- Idempotence turns the square-divisor construction into internal division. -/
theorem IsDirectedPrincipal.exists_square_divisor {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hidem : I * I = I) {x : R} (hx : x ∈ I) :
    ∃ b ∈ I, b ≠ 0 ∧ b^2 ∣ x :=
  hI.exists_square_dvd (hidem.symm ▸ hx)

/-- Every nonzero proper directed-principal idempotent ideal yields an actual
square-divisible sequence in the source domain. -/
theorem exists_squareDivisibleSequence_of_directedPrincipal_idempotent
    {I : Ideal R} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hI : IsDirectedPrincipal I) (hidem : I * I = I) :
    ∃ a : ℕ → R, IsSquareDivisibleSequence a ∧ ∀ n, a n ∈ I := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  let T := {x : R // x ∈ I ∧ x ≠ 0}
  have step (x : T) : ∃ y : T, y.val^2 ∣ x.val := by
    obtain ⟨b, hb, hb0, hbx⟩ := hI.exists_square_divisor hidem x.property.1
    exact ⟨⟨b, hb, hb0⟩, hbx⟩
  choose next hnext using step
  let seq : ℕ → T := fun n => (next^[n]) ⟨x, hx, hx0⟩
  refine ⟨fun n => (seq n).val, ?_, fun n => (seq n).property.1⟩
  constructor
  · exact fun n => (seq n).property.2
  · intro n hu
    exact hItop (I.eq_top_of_isUnit_mem (seq n).property.1 hu)
  · intro n
    simpa only [seq, Function.iterate_succ_apply'] using hnext (seq n)

/-- The successive first-power divisibilities of a square-divisible sequence. -/
theorem IsSquareDivisibleSequence.dvd_succ {a : ℕ → R}
    (ha : IsSquareDivisibleSequence a) (n : ℕ) : a (n+1) ∣ a n :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (ha.square_dvd n)

/-- Later terms divide earlier terms. -/
theorem IsSquareDivisibleSequence.dvd_of_le {a : ℕ → R}
    (ha : IsSquareDivisibleSequence a) {m n : ℕ} (h : m ≤ n) : a n ∣ a m := by
  induction h with
  | refl => exact dvd_rfl
  | @step n h ih => exact (ha.dvd_succ n).trans ih

/-- The actual increasing union of principal ideals of a square-divisible sequence. -/
def squareSequenceIdeal (a : ℕ → R) (ha : IsSquareDivisibleSequence a) : Ideal R where
  carrier := {x | ∃ n, a n ∣ x}
  zero_mem' := ⟨0, dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, dvd_add ((ha.dvd_of_le (Nat.le_max_left _ _)).trans hm)
      ((ha.dvd_of_le (Nat.le_max_right _ _)).trans hn)⟩
  smul_mem' := by
    rintro r x ⟨n, hn⟩
    exact ⟨n, dvd_mul_of_dvd_right hn r⟩

@[simp] theorem mem_squareSequenceIdeal (a : ℕ → R) (ha : IsSquareDivisibleSequence a)
    (x : R) : x ∈ squareSequenceIdeal a ha ↔ ∃ n, a n ∣ x := Iff.rfl

/-- The union is nonzero, proper, directed-principal and idempotent. -/
theorem squareSequenceIdeal_properties (a : ℕ → R) (ha : IsSquareDivisibleSequence a) :
    squareSequenceIdeal a ha ≠ ⊥ ∧ squareSequenceIdeal a ha ≠ ⊤ ∧
      IsDirectedPrincipal (squareSequenceIdeal a ha) ∧
      squareSequenceIdeal a ha * squareSequenceIdeal a ha = squareSequenceIdeal a ha := by
  classical
  let I := squareSequenceIdeal a ha
  have hmem (n : ℕ) : a n ∈ I := ⟨n, dvd_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    exact ha.ne_zero 0 (Ideal.mem_bot.mp (hz ▸ hmem 0))
  · intro ht
    obtain ⟨n, hn⟩ := (show (1 : R) ∈ I by change (1 : R) ∈ squareSequenceIdeal a ha; rw [ht]; trivial)
    exact ha.not_isUnit n (isUnit_iff_dvd_one.mpr hn)
  · intro s hs
    have finite_bound : ∃ N, ∀ x ∈ s, a N ∣ x := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        obtain ⟨m, hm⟩ := hs x (by simp)
        obtain ⟨n, hn⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
        refine ⟨max m n, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (ha.dvd_of_le (Nat.le_max_left _ _)).trans hm
        · exact (ha.dvd_of_le (Nat.le_max_right _ _)).trans (hn y hy)
    obtain ⟨N, hN⟩ := finite_bound
    exact ⟨a N, hmem N, ha.ne_zero N, hN⟩
  · apply le_antisymm Ideal.mul_le_left
    rintro x ⟨n, r, rfl⟩
    obtain ⟨w, hw⟩ := ha.square_dvd n
    have hprod : a n * r = a (n+1) * (a (n+1) * (w*r)) := by rw [hw]; ring
    rw [hprod]
    exact Ideal.mul_mem_mul (hmem (n+1)) (I.mul_mem_right _ (hmem (n+1)))

/-- Exact equivalence between the two source obstructions, in any domain. -/
theorem exists_directedPrincipal_idempotent_iff_squareDivisibleSequence :
    (∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsDirectedPrincipal I ∧ I*I=I) ↔
      ∃ a : ℕ → R, IsSquareDivisibleSequence a := by
  constructor
  · rintro ⟨I, hI0, hItop, hI, hidem⟩
    obtain ⟨a, ha, _⟩ := exists_squareDivisibleSequence_of_directedPrincipal_idempotent
      hI0 hItop hI hidem
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨squareSequenceIdeal a ha, squareSequenceIdeal_properties a ha⟩

/-- A square-divisible sequence contradicts actual strict-divisibility ACCP. -/
theorem IsSquareDivisibleSequence.not_wfDvdMonoid {a : ℕ → R}
    (ha : IsSquareDivisibleSequence a) : ¬ WfDvdMonoid R := by
  classical
  choose w hw using ha.square_dvd
  apply Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mpr
  refine ⟨a, fun n => a (n+1)*w n, ha.ne_zero, ?_, ?_⟩
  · intro n hu
    exact ha.not_isUnit (n+1) (isUnit_of_mul_isUnit_left hu)
  · intro n
    rw [hw n]
    ring

/-- ACCP excludes the actual directed-principal idempotent ideal obstruction. -/
theorem not_wfDvdMonoid_of_directedPrincipal_idempotent
    {I : Ideal R} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hI : IsDirectedPrincipal I) (hidem : I*I=I) : ¬ WfDvdMonoid R := by
  obtain ⟨a, ha, _⟩ := exists_squareDivisibleSequence_of_directedPrincipal_idempotent
    hI0 hItop hI hidem
  exact ha.not_wfDvdMonoid

/-- Bounded nonunit factorizations also exclude the obstruction. -/
theorem not_isBFDomain_of_directedPrincipal_idempotent [IsDomain R]
    {I : Ideal R} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hI : IsDirectedPrincipal I) (hidem : I*I=I) : ¬ Factorization.IsBFDomain R :=
  fun hR => not_wfDvdMonoid_of_directedPrincipal_idempotent hI0 hItop hI hidem hR.wfDvdMonoid


/-- Simultaneous internal division of a finite source set. Both the divisor and
all cofactors remain in the original idempotent ideal. -/
theorem IsDirectedPrincipal.exists_internal_divisor {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hidem : I*I=I)
    (s : Finset R) (hs : ∀ x ∈ s, x ∈ I) :
    ∃ b ∈ I, b ≠ 0 ∧ ∀ x ∈ s, ∃ r ∈ I, x=b*r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb, hb0, _⟩ := hI ∅ (by simp)
    exact ⟨b, hb, hb0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨b, hb, hb0, hbs⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    obtain ⟨d, hd, hd0, w, hw⟩ := hI.exists_square_divisor hidem (hs x (by simp))
    obtain ⟨e, he, he0, hed⟩ := hI {b,d} (by simpa using And.intro hb hd)
    obtain ⟨u, hu⟩ := hed b (by simp)
    obtain ⟨v, hv⟩ := hed d (by simp)
    refine ⟨e, he, he0, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨v*(d*w), I.mul_mem_left _ (I.mul_mem_right _ hd), ?_⟩
      rw [hw, pow_two, hv]
      ring
    · obtain ⟨r, hr, hbr⟩ := hbs y hy
      exact ⟨u*r, I.mul_mem_left _ hr, by rw [hbr, hu, mul_assoc]⟩


/-- Every fixed nonzero element has source-ideal factorizations of every positive
length. Each factor is an intrinsic nonunit because the ideal is proper. -/
theorem IsDirectedPrincipal.exists_factors_card_succ {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hItop : I ≠ ⊤) (hidem : I*I=I)
    {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) (n : ℕ) :
    ∃ s : Multiset R, s.card=n+1 ∧ s.prod=x ∧
      ∀ y ∈ s, y ∈ I ∧ y ≠ 0 ∧ ¬ IsUnit y := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨{x},by simp,by simp,?_⟩
    intro y hy
    have heq := Multiset.mem_singleton.mp hy
    subst y
    exact ⟨hx,hx0,fun hu => hItop (I.eq_top_of_isUnit_mem hx hu)⟩
  | succ n ih =>
    obtain ⟨b,hb,hb0,hd⟩ := hI.exists_internal_divisor hidem {x} (by simpa)
    obtain ⟨r,hr,heq⟩ := hd x (by simp)
    have hr0 : r ≠ 0 := by intro hz; exact hx0 (by simpa [hz] using heq)
    obtain ⟨s,hs,hprod,hfactors⟩ := ih hr hr0
    refine ⟨b ::ₘ s,?_,?_,?_⟩
    · simp [hs]
    · simpa only [Multiset.prod_cons,hprod] using heq.symm
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact ⟨hb,hb0,fun hu => hItop (I.eq_top_of_isUnit_mem hb hu)⟩
      · exact hfactors y hy

/-- A directed-principal idempotent ideal contains no source irreducible. -/
theorem IsDirectedPrincipal.not_irreducible_of_mem {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hItop : I ≠ ⊤) (hidem : I*I=I)
    {x : R} (hx : x ∈ I) : ¬ Irreducible x := by
  classical
  intro hirr
  obtain ⟨b,hb,_,hd⟩ := hI.exists_internal_divisor hidem {x} (by simpa)
  obtain ⟨r,hr,heq⟩ := hd x (by simp)
  rcases hirr.isUnit_or_isUnit heq with hu | hu
  · exact hItop (I.eq_top_of_isUnit_mem hb hu)
  · exact hItop (I.eq_top_of_isUnit_mem hr hu)

/-- A nonzero proper directed-principal idempotent ideal cannot be principal. -/
theorem IsDirectedPrincipal.not_isPrincipal [IsDomain R] {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hidem : I*I=I) : ¬ I.IsPrincipal := by
  intro hp
  let : I.IsPrincipal := hp
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I
  have haI : a ∈ I := by rw [ha]; exact Ideal.subset_span rfl
  have ha0 : a ≠ 0 := by intro hz; exact hI0 (by simpa [hz] using ha)
  obtain ⟨b,hb,_,w,hw⟩ := hI.exists_square_divisor hidem haI
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (ha ▸ hb)
  have h1 : 1=a*(t^2*w) := by
    apply mul_left_cancel₀ ha0
    calc
      a*1 = a := mul_one _
      _ = b^2*w := hw
      _ = a*(a*(t^2*w)) := by rw [ht]; ring
  exact hItop (I.eq_top_of_isUnit_mem haI (isUnit_iff_dvd_one.mpr ⟨t^2*w,h1⟩))

end HereditaryAtomicity
