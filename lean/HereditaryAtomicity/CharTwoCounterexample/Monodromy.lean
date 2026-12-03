import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Data.Finset.NoncommProd

/-!
# Permutation criteria for the ordinary cover

The two poles in the nonzero-endpoint fibre give a distinguished sheet and one
further inertia orbit. A transposition at a finite branch point then forces the
full symmetric group. For a finite collection of labelled fibres, isolated
transpositions give the full product group and allow an arithmetic lift to
prescribe all first returns simultaneously.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.Monodromy

open MulAction Equiv

/-- Transitivity on sheets and an inertia subgroup with a singleton orbit and
one complementary orbit imply two-transitivity. -/
theorem twoPretransitive_of_inertia_orbits {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] (I : Subgroup G) (a : X)
    (hfix : ∀ i ∈ I, i • a = a)
    (horbit : ∀ b ≠ a, ∀ c ≠ a, ∃ i ∈ I, i • b = c) :
    IsMultiplyPretransitive G X 2 := by
  apply is_two_pretransitive_iff.mpr
  intro b c d e hbc hde
  obtain ⟨g, hg⟩ := exists_smul_eq G b a
  obtain ⟨h, hh⟩ := exists_smul_eq G d a
  have hgc : g • c ≠ a := by rw [← hg]; exact (MulAction.injective g).ne hbc.symm
  have hhe : h • e ≠ a := by rw [← hh]; exact (MulAction.injective h).ne hde.symm
  obtain ⟨i, hi, hic⟩ := horbit _ hgc _ hhe
  refine ⟨h⁻¹ * i * g, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hg, hfix i hi, ← hh, inv_smul_smul]
  · simp only [mul_smul, hic, inv_smul_smul]

/-- In the two-pole case, one inertia transposition gives all permutations. -/
theorem eq_top_of_two_pole_inertia {X : Type*} [Finite X] [DecidableEq X] (G : Subgroup (Equiv.Perm X))
    [IsPretransitive G X] (I : Subgroup G) (a : X)
    (hfix : ∀ i ∈ I, i • a = a)
    (horbit : ∀ b ≠ a, ∀ c ≠ a, ∃ i ∈ I, i • b = c)
    (σ : Equiv.Perm X) (hs : σ.IsSwap) (hσ : σ ∈ G) : G = ⊤ :=
  Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (isPreprimitive_of_is_two_pretransitive
      (twoPretransitive_of_inertia_orbits I a hfix horbit)) σ hs hσ

/-- If each label has a branch transposition acting trivially on the other
labels, surjectivity on individual factors promotes the joint action to the
full product. -/
theorem product_eq_top_of_isolated_transpositions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Finite (X i)] [∀ i, DecidableEq (X i)]
    (G : Subgroup (∀ i, Equiv.Perm (X i)))
    (hproj : ∀ i (g : Equiv.Perm (X i)), ∃ f ∈ G, f i = g)
    (hisolated : ∀ i, ∃ s : Equiv.Perm (X i), s.IsSwap ∧ Pi.mulSingle i s ∈ G) :
    G = ⊤ := by
  have hall (i : ι) (p : Equiv.Perm (X i)) : Pi.mulSingle i p ∈ G := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy hf =>
      rw [Pi.mulSingle_mul]
      apply G.mul_mem _ hf
      obtain ⟨s, ⟨a, b, hab, rfl⟩, hs⟩ := hisolated i
      obtain ⟨u, hu⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hab hxy)
      obtain ⟨v, hv, hvi⟩ := hproj i u
      have hconj := G.mul_mem (G.mul_mem hv hs) (G.inv_mem hv)
      convert hconj using 1
      funext j
      by_cases hij : j = i
      · subst j
        simpa [hvi] using hu.symm
      · simp [Pi.mulSingle_eq_of_ne hij]
  apply top_unique
  intro f _
  rw [← Finset.noncommProd_mulSingle f]
  exact Finset.noncommProd_induction _ _ _ (· ∈ G) (fun _ _ => G.mul_mem) G.one_mem
    (fun i _ => hall i (f i))

variable {X I : Type*}

/-- The action on sheets of a tuple of permutations of the labelled fibres. -/
def permuteFibers (f : X → I) (k : ∀ i, Perm {x // f x = i}) : Perm X :=
  (Equiv.sigmaFiberEquiv f).permCongr (Perm.sigmaCongrRight k)

theorem permuteFibers_apply (f : X → I) (k : ∀ i, Perm {x // f x = i})
    {i : I} (x : {x // f x = i}) : permuteFibers f k x = (k i x).val := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- An arithmetic lift over a permutation of labels can be adjusted in one
kernel factor per selected orbit to prescribe all its first returns at once. -/
theorem exists_prescribed_fiber_returns
    (f : X → I) (g : Perm X) (p : Perm I) (hg : ∀ x, f (g x) = p (f x))
    (pick : Set I) (n : I → ℕ) (hn : ∀ i ∈ pick, 0 < n i)
    (hperiod : ∀ i ∈ pick, (p ^ n i) i = i)
    (havoid : ∀ i ∈ pick, ∀ j, 0 < j → j < n i → (p ^ j) i ∉ pick)
    (τ : ∀ i ∈ pick, Perm {x // f x = i}) :
    ∃ k : ∀ i, Perm {x // f x = i},
      (∀ i ∉ pick, k i = 1) ∧
      ∀ i (hi : i ∈ pick) (x : {x // f x = i}),
        ((permuteFibers f k * g) ^ n i) x.val = (τ i hi x).val := by
  classical
  have hmap (m : ℕ) (x : X) : f ((g ^ m) x) = (p ^ m) (f x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hg, ih]
  let back (i : I) (hi : i ∈ pick) : Perm {x // f x = i} :=
    (g ^ n i).subtypePerm (fun x => by
      rw [hmap]
      simpa only [hperiod i hi] using
        (show (p ^ n i) (f x) = (p ^ n i) i ↔ f x = i from (p ^ n i).injective.eq_iff))
  let k (i : I) : Perm {x // f x = i} :=
    if hi : i ∈ pick then τ i hi * (back i hi)⁻¹ else 1
  refine ⟨k, fun i hi => by simp [k, hi], ?_⟩
  intro i hi x
  let u := permuteFibers f k * g
  have unchanged (j : ℕ) (hj : j < n i) : (u ^ j) x.val = (g ^ j) x.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hx : f ((g ^ (j+1)) x.val) ∉ pick := by
        rw [hmap, x.property]
        exact havoid i hi (j+1) (Nat.succ_pos j) hj
      rw [pow_succ' u, Perm.mul_apply, ih (Nat.lt_trans (Nat.lt_succ_self j) hj)]
      change permuteFibers f k (g ((g ^ j) x.val)) = _
      rw [← Perm.mul_apply g (g ^ j), ← pow_succ' g j]
      let y : {y // f y = f ((g ^ (j+1)) x.val)} := ⟨_, rfl⟩
      exact (permuteFibers_apply f k y).trans (by simp [k, hx, y])
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (hn i hi).ne'
  change n i = j + 1 at hj
  change (u ^ n i) x.val = _
  rw [hj, pow_succ', Perm.mul_apply, unchanged j (by omega)]
  change permuteFibers f k (g ((g ^ j) x.val)) = _
  rw [← Perm.mul_apply g (g ^ j), ← pow_succ' g j, ← hj]
  change permuteFibers f k ((back i hi) x).val = _
  rw [permuteFibers_apply]
  simp [k, hi]

/-- When the full product of fibre permutations belongs to the arithmetic
group, the corrected lift stays in that group and still covers the given
permutation of labels. -/
theorem exists_group_lift_with_returns
    (f : X → I) (G : Subgroup (Perm X)) (g : G) (p : Perm I)
    (hg : ∀ x, f ((g : Perm X) x) = p (f x))
    (hkernel : ∀ k, permuteFibers f k ∈ G)
    (pick : Set I) (n : I → ℕ) (hn : ∀ i ∈ pick, 0 < n i)
    (hperiod : ∀ i ∈ pick, (p ^ n i) i = i)
    (havoid : ∀ i ∈ pick, ∀ j, 0 < j → j < n i → (p ^ j) i ∉ pick)
    (τ : ∀ i ∈ pick, Perm {x // f x = i}) :
    ∃ u : G, (∀ x, f ((u : Perm X) x) = p (f x)) ∧
      ∀ i (hi : i ∈ pick) (x : {x // f x = i}),
        ((u : Perm X) ^ n i) x.val = (τ i hi x).val := by
  obtain ⟨k, _, hk⟩ := exists_prescribed_fiber_returns f g p hg pick n hn hperiod havoid τ
  refine ⟨⟨permuteFibers f k * g, G.mul_mem (hkernel k) g.property⟩, ?_, hk⟩
  intro x
  let y : {z // f z = f ((g : Perm X) x)} := ⟨_, rfl⟩
  change f (permuteFibers f k y.val) = p (f x)
  rw [permuteFibers_apply]
  exact (k _ y).property.trans (hg x)

/-- Select a representative in every Frobenius orbit of a finite set of labels. -/
theorem exists_return_representatives [Finite I] (p : Perm I) :
    ∃ pick : Set I,
      (∀ i, ∃! b, b ∈ pick ∧ p.SameCycle b i) ∧
      (∀ i ∈ pick, 0 < Function.minimalPeriod p i) ∧
      (∀ i ∈ pick, (p ^ Function.minimalPeriod p i) i = i) ∧
      ∀ i ∈ pick, ∀ j, 0 < j → j < Function.minimalPeriod p i → (p ^ j) i ∉ pick := by
  classical
  let c := Perm.SameCycle.setoid p
  let rep (i : I) : I := (Quotient.mk c i).out
  have same (i : I) : p.SameCycle (rep i) i := @Quotient.mk_out I c i
  have agree {i b : I} (h : p.SameCycle i b) : rep i = rep b :=
    congrArg Quotient.out (@Quotient.sound I c i b h)
  refine ⟨{i | rep i = i}, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨rep i, ⟨agree (same i), same i⟩, ?_⟩
    rintro b ⟨hb, hi⟩
    exact hb.symm.trans (agree hi)
  · intro i _
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos p)
    change (⇑p)^[orderOf p] i = i
    rw [p.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  · intro i _
    rw [Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod p i
  · intro i hi j hj hjlt hreturn
    have heq : (p ^ j) i = i :=
      hreturn.symm.trans ((agree (Perm.SameCycle.refl p i).pow_right).symm.trans hi)
    apply (not_le_of_gt hjlt)
    apply Function.IsPeriodicPt.minimalPeriod_le hj
    change (⇑p)^[j] i = i
    simpa only [Perm.coe_pow] using heq

/-- Prescribe a full cycle on the sheet set above each representative label. -/
theorem exists_lift_transitive_at_representatives [Finite X] [Finite I]
    (f : X → I) (G : Subgroup (Perm X)) (g : G) (p : Perm I)
    (hg : ∀ x, f ((g : Perm X) x) = p (f x))
    (hkernel : ∀ k, permuteFibers f k ∈ G) :
    ∃ (u : G) (pick : Set I), (∀ x, f ((u : Perm X) x) = p (f x)) ∧
      (∀ i, ∃! b, b ∈ pick ∧ p.SameCycle b i) ∧
      ∀ i ∈ pick, ∀ x y, f x = i → f y = i →
        ∃ k : ℕ, ((u : Perm X) ^ (Function.minimalPeriod p i * k)) x = y := by
  classical
  obtain ⟨pick, hrep, hpos, hper, havoid⟩ := exists_return_representatives p
  have hcycles (i : I) : ∃ τ : Perm {x // f x = i}, τ.IsCycleOn Set.univ := by
    obtain ⟨τ, hτ, -⟩ := (Set.countable_univ : (Set.univ : Set {x // f x = i}).Countable).exists_cycleOn
    exact ⟨τ, hτ⟩
  choose τ hτ using hcycles
  obtain ⟨u, hu, hreturn⟩ := exists_group_lift_with_returns f G g p hg hkernel
    pick (Function.minimalPeriod p) hpos hper havoid (fun i _ => τ i)
  refine ⟨u, pick, hu, hrep, ?_⟩
  intro i hi x y hx hy
  obtain ⟨k, hk⟩ := (hτ i).exists_pow_eq' Set.finite_univ
    (Set.mem_univ (⟨x, hx⟩ : {x // f x = i})) (Set.mem_univ (⟨y, hy⟩ : {x // f x = i}))
  have hpow (j : ℕ) (z : {x // f x = i}) :
      ((u : Perm X) ^ (Function.minimalPeriod p i * j)) z.val = ((τ i ^ j) z).val := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      exact hreturn i hi _
  exact ⟨k, (hpow k ⟨x, hx⟩).trans (congrArg Subtype.val hk)⟩

/-- Full-cycle first returns transport along a label orbit. -/
theorem fiber_return_transitive_of_sameCycle [Finite I]
    (f : X → I) (u : Perm X) (p : Perm I) (hu : ∀ x, f (u x) = p (f x))
    {b i : I} (hbi : p.SameCycle b i)
    (hb : ∀ x y, f x = b → f y = b →
      ∃ k : ℕ, (u ^ (Function.minimalPeriod p b * k)) x = y) :
    ∀ x y, f x = i → f y = i →
      ∃ k : ℕ, (u ^ (Function.minimalPeriod p i * k)) x = y := by
  obtain ⟨m, hm⟩ := hbi.symm.exists_nat_pow_eq
  have move (n : ℕ) (x : X) : f ((u ^ n) x) = (p ^ n) (f x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hu, ih]
  have hpi : i ∈ Function.periodicPts p := by
    apply Function.mk_mem_periodicPts (orderOf_pos p)
    change (⇑p)^[orderOf p] i = i
    rw [p.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hperiod : Function.minimalPeriod p b = Function.minimalPeriod p i := by
    simpa only [p.iterate_eq_pow, hm] using Function.minimalPeriod_apply_iterate hpi m
  intro x y hx hy
  obtain ⟨k, h⟩ := hb ((u ^ m) x) ((u ^ m) y)
    (by rw [move, hx, hm]) (by rw [move, hy, hm])
  rw [hperiod] at h
  refine ⟨k, (u ^ m).injective ?_⟩
  rw [← Perm.mul_apply, pow_mul_comm, Perm.mul_apply]
  exact h

/-- An arithmetic group with the full geometric kernel contains a lift of
the given Frobenius with a transitive first return at every label. -/
theorem exists_lift_transitive_returns [Finite X] [Finite I]
    (f : X → I) (G : Subgroup (Perm X)) (g : G) (p : Perm I)
    (hg : ∀ x, f ((g : Perm X) x) = p (f x))
    (hkernel : ∀ k, permuteFibers f k ∈ G) :
    ∃ u : G, (∀ x, f ((u : Perm X) x) = p (f x)) ∧
      ∀ i x y, f x = i → f y = i →
        ∃ k : ℕ, ((u : Perm X) ^ (Function.minimalPeriod p i * k)) x = y := by
  obtain ⟨u, pick, hu, hrep, hcyc⟩ :=
    exists_lift_transitive_at_representatives f G g p hg hkernel
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨b, ⟨hb, hbi⟩, _⟩ := hrep i
  exact fiber_return_transitive_of_sameCycle f u p hu hbi (hcyc b hb)

/-- The full-cycle requirement is invariant under arithmetic conjugation on
both the sheets and the labels, as required for a Frobenius conjugacy class. -/
theorem fiber_returns_transitive_conj
    (f : X → I) (u a : Perm X) (p b : Perm I) (ha : ∀ x, f (a x) = b (f x))
    (hu : ∀ i x y, f x = i → f y = i →
      ∃ k : ℕ, (u ^ (Function.minimalPeriod p i * k)) x = y) :
    ∀ i x y, f x = i → f y = i →
      ∃ k : ℕ, ((a * u * a⁻¹) ^ (Function.minimalPeriod (b * p * b⁻¹) i * k)) x = y := by
  intro i x y hx hy
  have hm : Function.minimalPeriod (b * p * b⁻¹) i = Function.minimalPeriod p (b.symm i) := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change (⇑(b * p * b⁻¹))^[n] i = i ↔ (⇑p)^[n] (b.symm i) = b.symm i
    rw [Perm.iterate_eq_pow, Perm.iterate_eq_pow, conj_pow]
    change b ((p ^ n) (b.symm i)) = i ↔ _
    exact b.eq_symm_apply.symm
  have pull (z : X) (hz : f z = i) : f (a.symm z) = b.symm i := by
    apply b.injective
    simp [← ha, hz]
  obtain ⟨k, hk⟩ := hu _ _ _ (pull x hx) (pull y hy)
  refine ⟨k, ?_⟩
  rw [hm, conj_pow]
  change a ((u ^ _) (a.symm x)) = y
  exact a.eq_symm_apply.mp hk

end HereditaryAtomicity.CharTwoCounterexample.Monodromy
