import HereditaryAtomicity.DirectedPrincipal
import HereditaryAtomicity.SparseSelection
import HereditaryAtomicity.FiniteBranchCut
import Mathlib.Logic.Encodable.Basic

/-!
# Sparse source divisions inside directed-principal idempotent ideals

The generators and their quotients remain in the actual source ideal. The
resulting tail is an ideal of the source, not an assumed valuation conductor.
-/

noncomputable section
open scoped BigOperators NNReal
namespace HereditaryAtomicity

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Positive orders of a nonzero proper directed-principal idempotent ideal
are coinitial at zero. -/
theorem IsDirectedPrincipal.exists_order_lt {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hidem : I*I=I)
    (ν : R → ℝ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y)=ν x+ν y)
    (hnonneg : ∀ x, x ≠ 0 → 0 ≤ ν x)
    (hpos : ∀ x ∈ I, x ≠ 0 → 0 < ν x)
    (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ I, x ≠ 0 ∧ 0 < ν x ∧ ν x < ε := by
  classical
  by_contra hsmall
  have hlower : ∀ x ∈ I, x ≠ 0 → ε ≤ ν x := by
    intro x hx hx0
    exact le_of_not_gt (fun h => hsmall ⟨x, hx, hx0, hpos x hx hx0, h⟩)
  obtain ⟨a, ha, haI⟩ := exists_squareDivisibleSequence_of_directedPrincipal_idempotent
    hI0 hItop hI hidem
  have hdrop (n : ℕ) : ν (a (n+1)) + ε ≤ ν (a n) := by
    obtain ⟨w, hw⟩ := ha.square_dvd n
    have hw0 : w ≠ 0 := by intro hw0; exact ha.ne_zero n (by simp [hw0] at hw; exact hw)
    have heq : ν (a n) = ν (a (n+1)) + ν (a (n+1)) + ν w := by
      rw [hw, pow_two, hmul _ _ (mul_ne_zero (ha.ne_zero _) (ha.ne_zero _)) hw0,
        hmul _ _ (ha.ne_zero _) (ha.ne_zero _)]
    linarith [hlower _ (haI (n+1)) (ha.ne_zero (n+1)), hnonneg w hw0]
  have hbound (n : ℕ) : (n : ℝ)*ε + ν (a n) ≤ ν (a 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hdrop n
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (ν (a 0)/ε)
  have hgt : ν (a 0) < (n : ℝ)*ε := (div_lt_iff₀ hε).mp hn
  linarith [hbound n, hnonneg _ (ha.ne_zero n)]

/-- Finite source division may be achieved at an arbitrarily small positive order. -/
theorem IsDirectedPrincipal.exists_small_internal_divisor {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hidem : I*I=I)
    (ν : R → ℝ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y)=ν x+ν y)
    (hnonneg : ∀ x, x ≠ 0 → 0 ≤ ν x)
    (hpos : ∀ x ∈ I, x ≠ 0 → 0 < ν x)
    (s : Finset R) (hs : ∀ x ∈ s, x ∈ I) (ε : ℝ) (hε : 0 < ε) :
    ∃ b ∈ I, b ≠ 0 ∧ 0 < ν b ∧ ν b < ε ∧
      ∀ x ∈ s, ∃ r ∈ I, x=b*r := by
  classical
  obtain ⟨z, hz, hz0, _, hzε⟩ := hI.exists_order_lt hI0 hItop hidem ν hmul hnonneg hpos ε hε
  obtain ⟨b, hb, hb0, hd⟩ := hI.exists_internal_divisor hidem (insert z s) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · exact hs x hx)
  obtain ⟨r, _, hr⟩ := hd z (by simp)
  have hr0 : r ≠ 0 := by intro hr0; exact hz0 (by simpa [hr0] using hr)
  have hν : ν b ≤ ν z := by rw [hr, hmul _ _ hb0 hr0]; linarith [hnonneg r hr0]
  exact ⟨b, hb, hb0, hpos b hb hb0, hν.trans_lt hzε,
    fun x hx => hd x (Finset.mem_insert_of_mem hx)⟩

/-- A product of two internal divisors preserves all prescribed source divisions
while avoiding finitely many positive integral-submultiple obstructions. -/
theorem IsDirectedPrincipal.exists_sparse_internal_divisor {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hidem : I*I=I)
    (ν : R → ℝ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y)=ν x+ν y)
    (hnonneg : ∀ x, x ≠ 0 → 0 ≤ ν x)
    (hpos : ∀ x ∈ I, x ≠ 0 → 0 < ν x)
    (s : Finset R) (hs : ∀ x ∈ s, x ∈ I) (E : Finset ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ I, a ≠ 0 ∧ 0 < ν a ∧ ν a < ε ∧
      (∀ x ∈ s, ∃ r ∈ I, x=a*r) ∧
      ∀ q : ℕ, 0 < q → (q : ℝ)*ν a ∉ E := by
  classical
  obtain ⟨b, hb, hb0, hbpos, hbε, hdiv⟩ := hI.exists_small_internal_divisor
    hI0 hItop hidem ν hmul hnonneg hpos s hs (ε/2) (by positivity)
  obtain ⟨η, hη, hgap⟩ := real_submultiple_right_gap E (ν b) hbpos
  choose quot hquot using fun x : s => hdiv x x.property
  let t : Finset R := Finset.univ.image quot
  have ht : ∀ x ∈ t, x ∈ I := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hquot g).1
  obtain ⟨b', hb', hb'0, hb'pos, hb'ε, hdiv'⟩ := hI.exists_small_internal_divisor
    hI0 hItop hidem ν hmul hnonneg hpos t ht (min η (ε/2)) (by positivity)
  have hmulbb := hmul b b' hb0 hb'0
  refine ⟨b*b', I.mul_mem_left b hb', mul_ne_zero hb0 hb'0, ?_, ?_, ?_, ?_⟩
  · linarith
  · have := hb'ε.trans_le (min_le_right η (ε/2)); linarith
  · intro x hx
    obtain ⟨r, hr, heq⟩ := hdiv' (quot ⟨x,hx⟩) (Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨r, hr, ?_⟩
    calc
      x = b * quot ⟨x,hx⟩ := (hquot ⟨x,hx⟩).2
      _ = b * (b' * r) := by rw [heq]
      _ = b*b'*r := (mul_assoc _ _ _).symm
  · apply hgap
    · linarith
    · have := hb'ε.trans_le (min_le_left η (ε/2)); linarith


/-- An actual scalar monomial in a finite source prefix. -/
def directedPrefixMonomial (χ : ℕ → R) {n : ℕ} (a : Fin n → R)
    (r : ℕ) (d : Fin n → ℕ) : R := χ r * ∏ k, a k ^ d k

/-- Finite scheduling of every high scalar monomial; at stage n all exponents
and the scalar index are at most n. -/
def directedHighRequests (χ : ℕ → R) (ν : R → ℝ) (c : ℝ)
    {n : ℕ} (a : Fin n → R) : Finset R := by
  classical
  exact ((Finset.univ : Finset (Fin (n+1) × (Fin n → Fin (n+1)))).image
    (fun p => directedPrefixMonomial χ a p.1 (fun k => p.2 k))).filter (fun x => c < ν x)

theorem directedPrefixMonomial_ne_zero (χ : ℕ → R) (hχ : ∀ r, χ r ≠ 0)
    {n : ℕ} (a : Fin n → R) (ha : ∀ k, a k ≠ 0) (r : ℕ) (d : Fin n → ℕ) :
    directedPrefixMonomial χ a r d ≠ 0 := by
  exact mul_ne_zero (hχ r) (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ha k))

/-- Every high scheduled monomial belongs to the original source ideal. -/
theorem directedHighRequests_good {I : Ideal R} (χ : ℕ → R) (ν : R → ℝ) (c : ℝ)
    (hχ : ∀ r, χ r ≠ 0) (hscalar : ∀ r, c < ν (χ r) → χ r ∈ I)
    {n : ℕ} (a : Fin n → R) (haI : ∀ k, a k ∈ I) (ha0 : ∀ k, a k ≠ 0) :
    ∀ x ∈ directedHighRequests χ ν c a, x ∈ I ∧ x ≠ 0 ∧ c < ν x := by
  classical
  intro x hx
  obtain ⟨hx, hhigh⟩ := Finset.mem_filter.mp hx
  obtain ⟨⟨r,d⟩, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨?_, directedPrefixMonomial_ne_zero χ hχ a ha0 r (fun k => d k), hhigh⟩
  by_cases hd : ∀ k, (d k : ℕ)=0
  · have heq : directedPrefixMonomial χ a r (fun k => d k) = χ r := by
      simp [directedPrefixMonomial, hd]
    exact heq ▸ hscalar r (heq ▸ hhigh)
  · push Not at hd
    obtain ⟨k, hk⟩ := hd
    apply I.mul_mem_left
    apply I.mem_of_dvd (Finset.dvd_prod_of_mem (fun j => a j^(d j : ℕ)) (Finset.mem_univ k))
    exact I.mem_of_dvd (dvd_pow_self (a k) hk) (haI k)

/-- A finite sparse prefix together with its finite, high source-division requests. -/
structure DirectedSparseStage (I : Ideal R) (χ : ℕ → R) (ν : R → ℝ)
    (c β : ℝ) (x : R) (n : ℕ) where
  values : Fin n → R
  values_mem : ∀ k, values k ∈ I
  values_ne_zero : ∀ k, values k ≠ 0
  sparse : SparsePrefix c β (fun k => ν (values k))
  generators : Finset R
  generators_good : ∀ g ∈ generators, g ∈ I ∧ g ≠ 0 ∧ c < ν g
  endpoint_mem : x ∈ generators
  requests_subset : directedHighRequests χ ν c values ⊆ generators

theorem directedSparseStage_step {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hidem : I*I=I)
    (ν : R → ℝ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y)=ν x+ν y)
    (hnonneg : ∀ x, x ≠ 0 → 0 ≤ ν x)
    (hpos : ∀ x ∈ I, x ≠ 0 → 0 < ν x)
    (χ : ℕ → R) (hχ : ∀ r, χ r ≠ 0) (c β : ℝ)
    (hscalar : ∀ r, c < ν (χ r) → χ r ∈ I)
    (x : R) (n : ℕ) (s : DirectedSparseStage I χ ν c β x n) :
    ∃ t : DirectedSparseStage I χ ν c β x (n+1),
      (∀ k : Fin n, t.values k.castSucc=s.values k) ∧
      s.generators ⊆ t.generators ∧
      ∀ g ∈ s.generators, ∃ q ∈ t.generators, g=t.values (Fin.last n)*q := by
  classical
  obtain ⟨g₀, hg₀, hmin⟩ := s.generators.exists_min_image (fun g => ν g-c) ⟨x,s.endpoint_mem⟩
  obtain ⟨E,hE⟩ := sparsePrefix_extension _ s.sparse
  obtain ⟨a, haI, ha0, hapos, hasmall, hdiv, hav⟩ := hI.exists_sparse_internal_divisor
    hI0 hItop hidem ν hmul hnonneg hpos s.generators
    (fun g hg => (s.generators_good g hg).1) E (ν g₀-c) (by linarith [(s.generators_good g₀ hg₀).2.2])
  choose quot hquot using fun g : s.generators => hdiv g g.property
  let vals : Fin (n+1) → R := Fin.snoc s.values a
  have hvalsI : ∀ k, vals k ∈ I := by
    intro k; refine Fin.lastCases ?_ ?_ k
    · simpa [vals] using haI
    · intro j; simpa [vals] using s.values_mem j
  have hvals0 : ∀ k, vals k ≠ 0 := by
    intro k; refine Fin.lastCases ?_ ?_ k
    · simpa [vals] using ha0
    · intro j; simpa [vals] using s.values_ne_zero j
  let Q : Finset R := Finset.univ.image quot
  have hQ : ∀ q ∈ Q, q ∈ I ∧ q ≠ 0 ∧ c < ν q := by
    intro q hq
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hq
    have hg0 := (s.generators_good g g.property).2.1
    have hq0 : quot g ≠ 0 := by
      intro hz
      exact hg0 (by simpa [hz] using (hquot g).2)
    refine ⟨(hquot g).1, hq0, ?_⟩
    have heq : ν g = ν a + ν (quot g) := by rw [(hquot g).2, hmul _ _ ha0 hq0]
    have hbound := hmin g g.property
    linarith
  let G := s.generators ∪ Q ∪ directedHighRequests χ ν c vals
  have hgood : ∀ g ∈ G, g ∈ I ∧ g ≠ 0 ∧ c < ν g := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact s.generators_good g hg
      · exact hQ g hg
    · exact directedHighRequests_good χ ν c hχ hscalar vals hvalsI hvals0 g hg
  have hG : s.generators ⊆ G := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  let t : DirectedSparseStage I χ ν c β x (n+1) := {
    values := vals
    values_mem := hvalsI
    values_ne_zero := hvals0
    sparse := by
      have heq : (fun k => ν (vals k)) = Fin.snoc (fun k => ν (s.values k)) (ν a) := by
        funext k; refine Fin.lastCases ?_ ?_ k <;> simp [vals]
      rw [heq]
      exact hE _ hapos hav
    generators := G
    generators_good := hgood
    endpoint_mem := hG s.endpoint_mem
    requests_subset := fun _ hg => Finset.mem_union_right _ hg }
  refine ⟨t, ?_, hG, ?_⟩
  · intro k; simp [t, vals]
  · intro g hg
    refine ⟨quot ⟨g,hg⟩, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨g,hg⟩, Finset.mem_univ _, rfl⟩
    · simpa [t,vals] using (hquot ⟨g,hg⟩).2


/-- The adaptive sparse recursion retains every source-division request and
schedules every high monomial. -/
theorem exists_directed_sparse_requests {I : Ideal R}
    (hI : IsDirectedPrincipal I) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hidem : I*I=I)
    (ν : R → ℝ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y)=ν x+ν y)
    (hnonneg : ∀ x, x ≠ 0 → 0 ≤ ν x)
    (hpos : ∀ x ∈ I, x ≠ 0 → 0 < ν x)
    (χ : ℕ → R) (hχ : ∀ r, χ r ≠ 0) (c β : ℝ)
    (hscalar : ∀ r, c < ν (χ r) → χ r ∈ I)
    (hβ : ∀ r : ℕ, (r:ℝ) ≠ β)
    (x : R) (hxI : x ∈ I) (hx0 : x ≠ 0) (hxhigh : c < ν x) :
    ∃ a : ℕ → R, ∃ G : ℕ → Finset R,
      (∀ n, a n ∈ I ∧ a n ≠ 0) ∧
      (∀ n, SparsePrefix c β (fun k : Fin n => ν (a k))) ∧
      Monotone G ∧
      (∀ n g, g ∈ G n → g ∈ I ∧ g ≠ 0 ∧ c < ν g) ∧
      x ∈ G 0 ∧
      (∀ n g, g ∈ G n → ∃ q ∈ G (n+1), g=a n*q) ∧
      ∀ n, directedHighRequests χ ν c (fun k : Fin n => a k) ⊆ G n := by
  classical
  let empty : Fin 0 → R := Fin.elim0
  let initial : DirectedSparseStage I χ ν c β x 0 := {
    values := empty
    values_mem := fun k => Fin.elim0 k
    values_ne_zero := fun k => Fin.elim0 k
    sparse := by
      convert sparsePrefix_empty c β hβ using 1
    generators := {x} ∪ directedHighRequests χ ν c empty
    generators_good := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · have hgeq := Finset.mem_singleton.mp hg
        subst g
        exact ⟨hxI,hx0,hxhigh⟩
      · exact directedHighRequests_good χ ν c hχ hscalar empty (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) g hg
    endpoint_mem := Finset.mem_union_left _ (Finset.mem_singleton_self _)
    requests_subset := fun _ hg => Finset.mem_union_right _ hg }
  choose next hnext using fun n (s : DirectedSparseStage I χ ν c β x n) =>
    directedSparseStage_step hI hI0 hItop hidem ν hmul hnonneg hpos χ hχ c β hscalar x n s
  let f : (n : ℕ) → DirectedSparseStage I χ ν c β x n :=
    Nat.rec initial (fun n s => next n s)
  have hcompat (n : ℕ) (k : Fin n) : (f (n+1)).values k.castSucc=(f n).values k :=
    (hnext n (f n)).1 k
  let a : ℕ → R := fun n => (f (n+1)).values (Fin.last n)
  have hpref : ∀ n, ∀ k : Fin n, (f n).values k=a k := by
    intro n
    induction n with
    | zero => exact fun k => Fin.elim0 k
    | succ n ih =>
      intro k
      refine Fin.lastCases ?_ ?_ k
      · rfl
      · intro j; exact (hcompat n j).trans (ih j)
  refine ⟨a, fun n => (f n).generators, ?_, ?_, ?_, ?_, initial.endpoint_mem, ?_, ?_⟩
  · intro n
    exact ⟨(f (n+1)).values_mem _, (f (n+1)).values_ne_zero _⟩
  · intro n
    have heq : (fun k : Fin n => ν (a k)) = (fun k => ν ((f n).values k)) := by
      funext k; rw [hpref]
    rw [heq]
    exact (f n).sparse
  · apply monotone_nat_of_le_succ
    exact fun n => (hnext n (f n)).2.1
  · exact fun n => (f n).generators_good
  · intro n g hg
    exact (hnext n (f n)).2.2 g hg
  · intro n
    have heq : (fun k : Fin n => a k)=(f n).values := by funext k; exact (hpref n k).symm
    rw [heq]
    exact (f n).requests_subset

/-- The actual increasing union of the ideals generated by finite request sets. -/
def directedRequestIdeal (G : ℕ → Finset R) (hG : Monotone G) : Ideal R where
  carrier := {x | ∃ n, x ∈ Ideal.span (G n : Set R)}
  zero_mem' := ⟨0, (Ideal.span _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n, (Ideal.span _).add_mem ?_ ?_⟩
    · exact Ideal.span_mono (hG (Nat.le_max_left _ _)) hm
    · exact Ideal.span_mono (hG (Nat.le_max_right _ _)) hn
  smul_mem' := by
    rintro r x ⟨n,hn⟩
    exact ⟨n,(Ideal.span _).smul_mem r hn⟩

omit [IsDomain R] in
theorem mem_directedRequestIdeal_of_mem (G : ℕ → Finset R) (hG : Monotone G)
    (n : ℕ) {x : R} (hx : x ∈ G n) : x ∈ directedRequestIdeal G hG :=
  ⟨n,Ideal.subset_span hx⟩

omit [IsDomain R] in
theorem directedRequestIdeal_le (G : ℕ → Finset R) (hG : Monotone G)
    (J : Ideal R) (hJ : ∀ n x, x ∈ G n → x ∈ J) : directedRequestIdeal G hG ≤ J := by
  rintro x ⟨n,hx⟩
  exact Ideal.span_le.mpr (hJ n) hx

omit [IsDomain R] in
/-- Divisions of finite requests extend by source linearity to every member
of the actual source ideal. -/
theorem directedRequestIdeal_splits (a : ℕ → R) (G : ℕ → Finset R) (hG : Monotone G)
    (hdiv : ∀ n g, g ∈ G n → ∃ q ∈ G (n+1), g=a n*q)
    {x : R} (hx : x ∈ directedRequestIdeal G hG) :
    ∃ n, ∃ q ∈ directedRequestIdeal G hG, x=a n*q := by
  obtain ⟨n,hn⟩ := hx
  let J := directedRequestIdeal G hG
  have hle : Ideal.span (G n : Set R) ≤ J * Ideal.span {a n} := by
    apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨q,hq,heq⟩ := hdiv n g hg
    apply Ideal.mem_mul_span_singleton.mpr
    exact ⟨q,mem_directedRequestIdeal_of_mem G hG (n+1) hq, by simpa [mul_comm] using heq.symm⟩
  obtain ⟨q,hq,heq⟩ := Ideal.mem_mul_span_singleton.mp (hle hn)
  exact ⟨n,q,hq,by simpa [mul_comm] using heq.symm⟩

omit [IsDomain R] in
/-- A sufficiently late finite request set contains any prescribed high
monomial in the full sequence. -/
theorem high_monomial_mem_directedRequestIdeal
    (χ : ℕ → R) (ν : R → ℝ) (c : ℝ) (a : ℕ → R)
    (G : ℕ → Finset R) (hG : Monotone G)
    (hrequests : ∀ n, directedHighRequests χ ν c (fun k : Fin n => a k) ⊆ G n)
    (r : ℕ) (d : ℕ →₀ ℕ)
    (hhigh : c < ν (χ r * ∏ k ∈ d.support, a k^d k)) :
    χ r * ∏ k ∈ d.support, a k^d k ∈ directedRequestIdeal G hG := by
  classical
  let n := max r (max (d.support.sup id) (d.support.sup d)) + 1
  have hr : r < n+1 := by dsimp [n]; omega
  have hdindex : ∀ k ∈ d.support, k < n := by
    intro k hk
    have hkbound : k ≤ d.support.sup id := Finset.le_sup (f := id) hk
    dsimp [n]; omega
  have hdvalue : ∀ k, d k < n+1 := by
    intro k
    by_cases hk : k ∈ d.support
    · have := Finset.le_sup (f := d) hk
      dsimp [n]; omega
    · rw [Finsupp.notMem_support_iff.mp hk]
      omega
  have heval : directedPrefixMonomial χ (fun k : Fin n => a k) r (fun k => d k) =
      χ r * ∏ k ∈ d.support, a k^d k := by
    dsimp only [directedPrefixMonomial]
    congr 1
    have hsupport : d.support ⊆ Finset.range n := fun k hk => Finset.mem_range.mpr (hdindex k hk)
    exact (Fin.prod_univ_eq_prod_range (fun k => a k^d k) n).trans
      (Finsupp.prod_of_support_subset d hsupport (fun k m => a k^m) (by simp)).symm
  apply mem_directedRequestIdeal_of_mem G hG n
  apply hrequests n
  apply Finset.mem_filter.mpr
  refine ⟨?_, heval.symm ▸ hhigh⟩
  apply Finset.mem_image.mpr
  refine ⟨(⟨r,hr⟩,fun k : Fin n => ⟨d k,hdvalue k⟩),Finset.mem_univ _,?_⟩
  exact heval


/-- The full adaptive construction produces an actual source ideal with all
high scalar monomials and every selected internal division. -/
theorem exists_directed_sparse_source_ideal
    {K : Type*} [Field K] (v : Valuation K ℝ≥0) (B : Subring K)
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) (hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b)
    (χ : ℕ → B) (hχ : ∀ r, χ r ≠ 0) (c : ℝ)
    (hscalar : ∀ r, c < realValuationOrder v (χ r) → χ r ∈ H)
    (x : B) (hxH : x ∈ H) (hx0 : x ≠ 0) (hxhigh : c < realValuationOrder v x)
    (hβ : ∀ r : ℕ, (r:ℝ) ≠ realValuationOrder v x) :
    ∃ a : ℕ → B, ∃ I : Ideal B,
      (∀ n, a n ∈ H ∧ a n ≠ 0 ∧ 0 < realValuationOrder v (a n)) ∧
      I ≤ H ∧ x ∈ I ∧ I ≠ ⊥ ∧
      (∀ y ∈ I, y ≠ 0 → c < realValuationOrder v y) ∧
      (∀ r d, c < realValuationOrder v (χ r * ∏ k ∈ (d : ℕ →₀ ℕ).support, a k^d k) →
        χ r * ∏ k ∈ d.support, a k^d k ∈ I) ∧
      (∀ y ∈ I, ∃ n, ∃ q ∈ I, y=a n*q) ∧
      (∀ n, SparsePrefix c (realValuationOrder v x) (fun k : Fin n => realValuationOrder v (a k))) ∧
      realValuationOrder v x ∉ sparseValueMonoid (fun n => realValuationOrder v (a n)) := by
  let ν : B → ℝ := fun y => realValuationOrder v y
  have hmul : ∀ y z : B, y ≠ 0 → z ≠ 0 → ν (y*z)=ν y+ν z := by
    intro y z hy hz
    exact realValuationOrder_mul v (Subtype.coe_ne_coe.mpr hy) (Subtype.coe_ne_coe.mpr hz)
  obtain ⟨a,G,ha,hsparse,hG,hgood,hxG,hdiv,hrequests⟩ :=
    exists_directed_sparse_requests hH hH0 hHtop hidem ν hmul hB hHpos
      χ hχ c (ν x) hscalar hβ x hxH hx0 hxhigh
  let I := directedRequestIdeal G hG
  have hxI : x ∈ I := mem_directedRequestIdeal_of_mem G hG 0 hxG
  have hIH : I ≤ H := directedRequestIdeal_le G hG H (fun n g hg => (hgood n g hg).1)
  let tail := realValuationTail (fun _ : Unit => v) B (fun b hb _ => hB b hb) c
  have hItail : I ≤ tail := directedRequestIdeal_le G hG tail
    (fun n g hg => Or.inr (fun _ => (hgood n g hg).2.2))
  refine ⟨a,I,?_,hIH,hxI,?_,?_,?_,?_,hsparse,?_⟩
  · intro n
    exact ⟨(ha n).1,(ha n).2,hHpos _ (ha n).1 (ha n).2⟩
  · intro hz
    exact hx0 (Ideal.mem_bot.mp (hz ▸ hxI))
  · intro y hy hy0
    exact (hItail hy).resolve_left hy0 ()
  · exact high_monomial_mem_directedRequestIdeal χ ν c a G hG hrequests
  · exact fun y hy => directedRequestIdeal_splits a G hG hdiv hy
  · rintro ⟨r,d,heq⟩
    exact sparse_prefixes_avoid (fun n => ν (a n)) c (ν x) hsparse r d heq.symm

end HereditaryAtomicity
