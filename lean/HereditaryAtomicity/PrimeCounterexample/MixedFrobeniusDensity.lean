import HereditaryAtomicity.PrimeCounterexample.MixedSpecialization
import HereditaryAtomicity.PrimeCounterexample.FrobeniusRootOrbits
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The Frobenius class in Entin's cubic specialization

For a separable specialization, arithmetic Frobenius is a single cycle on
its roots precisely when the specialized polynomial is irreducible. Over a
label with residue degree ν there are ν successive permutations between
the ν sets of geometric roots. The fraction of choices with cyclic first
return is exactly 1/d, where d is the geometric degree. Labels of differing
residue degrees give the product of these fractions.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusDensity

open Polynomial
open scoped Polynomial

noncomputable section

section Frobenius

variable {k L : Type*} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]

/-- Relative arithmetic Frobenius on the actual roots in a finite overfield. -/
def rootFrobenius (P : k[X]) : Equiv.Perm (P.rootSet L) where
  toFun x := ⟨(FiniteField.frobeniusAlgEquivOfAlgebraic k L) x,
    rootSet_mapsTo (FiniteField.frobeniusAlgEquivOfAlgebraic k L).toAlgHom x.property⟩
  invFun x := ⟨(FiniteField.frobeniusAlgEquivOfAlgebraic k L).symm x,
    rootSet_mapsTo (FiniteField.frobeniusAlgEquivOfAlgebraic k L).symm.toAlgHom x.property⟩
  left_inv _ := Subtype.ext (AlgEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (AlgEquiv.apply_symm_apply _ _)

theorem rootFrobenius_pow (P : k[X]) (x : P.rootSet L) (j : ℕ) :
    (((rootFrobenius P ^ j) x : P.rootSet L) : L) = (x : L) ^ (Nat.card k ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((rootFrobenius P ^ j) x : P.rootSet L) : L) ^ Fintype.card k = _
    rw [ih, ← pow_mul, ← Fintype.card_eq_nat_card, pow_succ]

/-- Each root orbit has the degree of its irreducible factor: its least
Frobenius period is the degree of the minimal polynomial of the root. -/
theorem rootFrobenius_period (P : k[X]) (x : P.rootSet L) :
    Function.minimalPeriod (rootFrobenius P) x = (minpoly k (x : L)).natDegree := by
  have he (j : ℕ) : Function.minimalPeriod (rootFrobenius P) x ∣ j ↔
      (minpoly k (x : L)).natDegree ∣ j := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,
      CharTwoCounterexample.residueDegree_dvd_iff_frobenius_return (Algebra.IsIntegral.isIntegral _)]
    change (rootFrobenius P)^[j] x = x ↔ _
    rw [(rootFrobenius P).iterate_eq_pow, Subtype.ext_iff, rootFrobenius_pow]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

/-- The open squarefree locus in Entin's parameter space. On this locus
irreducibility is exactly the single-cycle Frobenius condition. -/
theorem irreducible_iff_rootFrobenius_isCycleOn {P : k[X]} (hm : P.Monic) (hd : 0 < P.natDegree)
    (hsep : P.Separable) (hsp : (P.map (algebraMap k L)).Splits) :
    Irreducible P ↔ (rootFrobenius (L := L) P).IsCycleOn Set.univ := by
  classical
  have hc := card_rootSet_eq_natDegree hsep hsp
  constructor
  · intro h
    refine ⟨(rootFrobenius P).bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨j, _, hj⟩ := exists_frobenius_pow_of_irreducible_roots
      (Module.card_eq_pow_finrank (K := k) (V := L)) hm h
      (aeval_eq_zero_of_mem_rootSet x.property) (aeval_eq_zero_of_mem_rootSet y.property)
    exact ⟨(j : ℤ), by
      rw [zpow_natCast]
      exact Subtype.ext ((rootFrobenius_pow P x j).trans (Fintype.card_eq_nat_card ▸ hj.symm))⟩
  · intro h
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hc ▸ hd)
    have hx := aeval_eq_zero_of_mem_rootSet x.property
    have hi : IsIntegral k (x : L) := ⟨P, hm, hx⟩
    have hu : (rootFrobenius (L := L) P).IsCycleOn (Finset.univ : Finset (P.rootSet L)) := by simpa
    have hdiv (j : ℕ) : (minpoly k (x : L)).natDegree ∣ j ↔ P.natDegree ∣ j := by
      rw [CharTwoCounterexample.residueDegree_dvd_iff_frobenius_return hi, ← hc, ← Finset.card_univ,
        ← hu.pow_apply_eq (Finset.mem_univ x), ← rootFrobenius_pow P x j, Subtype.ext_iff]
    have he := Nat.dvd_antisymm ((hdiv _).mpr dvd_rfl) ((hdiv _).mp dvd_rfl)
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd k _ hx) he.symm.le]
    exact minpoly.irreducible hi

/-- Frobenius in the finite splitting field of the specialized polynomial. -/
def splittingFrobenius (P : k[X]) : Equiv.Perm (P.rootSet P.SplittingField) :=
  let := Fintype.ofFinite P.SplittingField
  rootFrobenius P

theorem irreducible_iff_single_cycle {P : k[X]} (hm : P.Monic) (hd : 0 < P.natDegree) :
    Irreducible P ↔ P.Separable ∧ (splittingFrobenius P).IsCycleOn Set.univ := by
  let := Fintype.ofFinite P.SplittingField
  constructor
  · intro h
    have hsep := PerfectField.separable_of_irreducible h
    exact ⟨hsep, (irreducible_iff_rootFrobenius_isCycleOn hm hd hsep (SplittingField.splits P)).mp h⟩
  · rintro ⟨hsep, h⟩
    exact (irreducible_iff_rootFrobenius_isCycleOn hm hd hsep (SplittingField.splits P)).mpr h

end Frobenius

section Cubics

open MixedSpecialization Module

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- The specialization of the descended orbit product has the geometric
degree multiplied by the degree of the label field. -/
theorem orbit_eval_isMonicOfDegree {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (G : L[X][X]) (f : K[X]) {d : ℕ}
    (h : (G.eval (f.map (algebraMap K L))).IsMonicOfDegree d) :
    ((orbitPolynomial K G).eval f).IsMonicOfDegree (finrank K L * d) := by
  classical
  let Q := G.eval (f.map (algebraMap K L))
  have hprod := orbit_specialization_map G _ (orbitPolynomial_map G) f
  have hm (σ : L ≃ₐ[K] L) : (Q.map σ.toRingHom).Monic := h.monic.map _
  have hmon : ((orbitPolynomial K G).eval f).Monic := by
    apply (monic_map_iff (f := algebraMap K L)).mp
    rw [hprod]
    exact monic_prod_of_monic _ _ fun σ _ => hm σ
  refine ⟨?_, hmon⟩
  rw [← hmon.natDegree_map (algebraMap K L), hprod, natDegree_prod_of_monic _ _ (fun σ _ => hm σ)]
  have hdeg (σ : L ≃ₐ[K] L) : (Q.map σ.toRingHom).natDegree = d :=
    (h.monic.natDegree_map _).trans h.natDegree_eq
  change ∑ σ : L ≃ₐ[K] L, (Q.map σ.toRingHom).natDegree = _
  simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank]
  rfl

variable {I ι : Type*} [Fintype I] [Fintype ι]
    (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]

/-- On the actual orbit products, the cubics counted for simultaneous
irreducibility are exactly the squarefree full-cycle specializations. -/
theorem mem_tagged_cubics_iff (e w : (i : I) → L i) (h : (i : I) → ι → L i)
    (slot : ι → ℕ) {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) (c : Parameters K) :
    c ∈ irreducibleCubics (labelOrbit (K := K) L e w h slot m n) ↔
      c.2.2.2 ≠ 0 ∧ ∀ i, let P := (labelOrbit (K := K) L e w h slot m n i).eval (polynomial c)
      P.Separable ∧ (splittingFrobenius P).IsCycleOn Set.univ := by
  classical
  rw [mem_irreducibleCubics]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  let φ := algebraMap K (L i)
  let G := graph (e i) (w i) (X^5 + X^6 + ∑ j, C (h i j) * X^slot j) m n
  have hf : (polynomial c).map φ =
      MixedOrdinary.cubic (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) := by
    simp [polynomial, MixedOrdinary.cubic]
  have hm := taggedFibre_isMonicOfDegree (m := m) (e i) (w i) (h i) slot (φ c.1) (φ c.2.1)
    (φ c.2.2.1) (φ c.2.2.2) hn hs
  have hG : (G.eval ((polynomial c).map φ)).IsMonicOfDegree (if e i = 0 then n else m+n) := by
    rw [hf]
    unfold G
    rw [eval_graph_cubic]
    exact hm
  have hP := orbit_eval_isMonicOfDegree G (polynomial c) hG
  apply irreducible_iff_single_cycle hP.monic
  rw [hP.natDegree_eq]
  exact Nat.mul_pos finrank_pos (by split <;> omega)

end Cubics

section Coset

open Fin.NatCast

/-- Composition of the sheet bijections in traversal order. -/
def traversal {G : Type*} [Monoid G] : (r : ℕ) → (Fin r → G) → G
  | 0, _ => 1
  | r + 1, w => w (Fin.last r) * traversal r (Fin.init w)

/-- The arithmetic coset above the fixed rotation of a label of residue
degree r+1, written in labelled geometric sheet coordinates. -/
abbrev Coset (d r : ℕ) := Fin (r+1) → Equiv.Perm (Fin d)

/-- One Frobenius step advances the constant-field embedding and carries the
geometric sheet by its edge permutation. -/
def step {d r : ℕ} (w : Coset d r) (v : Fin (r+1) × Fin d) : Fin (r+1) × Fin d :=
  (v.1 + 1, w v.1 v.2)

private theorem iterate_step {d r : ℕ} (w : Coset d r) (x : Fin d) (j : ℕ) :
    (step w)^[j] (0,x) = ((j : Fin (r+1)),
      traversal j (fun i => w (i.val : Fin (r+1))) x) := by
  induction j with
  | zero => simp [traversal]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [step, traversal, Equiv.Perm.mul_apply]
    rfl

/-- After one trip through the residue embeddings the actual sheet action
is the ordered product of the edge permutations. -/
theorem first_return {d r : ℕ} (w : Coset d r) (x : Fin d) :
    (step w)^[r+1] (0,x) = (0, traversal (r+1) w x) := by
  simpa using iterate_step w x (r+1)

/-- The sheet action is a permutation even when the label has residue degree one. -/
def stepPerm {d r : ℕ} (w : Coset d r) : Equiv.Perm (Fin (r+1) × Fin d) where
  toFun := step w
  invFun v := (v.1 - 1, (w (v.1 - 1)).symm v.2)
  left_inv v := by simp [step]
  right_inv v := by simp [step]

private theorem tours {d r : ℕ} (w : Coset d r) (x : Fin d) (j : ℕ) :
    (stepPerm w ^ ((r+1)*j)) (0,x) = (0, (traversal (r+1) w ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm ((r+1)*j) (r+1), pow_add, Equiv.Perm.mul_apply, ih,
      ← (stepPerm w).iterate_eq_pow, pow_succ', Equiv.Perm.mul_apply]
    exact first_return w _

/-- The arithmetic permutation is one cycle on the whole orbit of geometric
sheets exactly when its return is one cycle on a single label. -/
theorem step_isCycleOn_iff {d r : ℕ} (w : Coset d r) :
    (stepPerm w).IsCycleOn Set.univ ↔ (traversal (r+1) w).IsCycleOn Set.univ := by
  constructor
  · intro h
    refine ⟨(traversal (r+1) w).bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨n, hn⟩ := (h.2 (Set.mem_univ (0,x)) (Set.mem_univ (0,y))).exists_nat_pow_eq
    have hi := congrArg Prod.fst hn
    rw [← (stepPerm w).iterate_eq_pow] at hi
    change ((step w)^[n] (0,x)).1 = 0 at hi
    rw [iterate_step] at hi
    obtain ⟨j, rfl⟩ := Fin.natCast_eq_zero.mp hi
    rw [tours] at hn
    exact ⟨(j : ℤ), by simpa using congrArg Prod.snd hn⟩
  · intro h
    refine ⟨(stepPerm w).bijective.bijOn_univ, fun ⟨i,x⟩ _ ⟨j,y⟩ _ => ?_⟩
    let path (i : Fin (r+1)) := traversal i.val (fun u => w (u.val : Fin (r+1)))
    have reach (i : Fin (r+1)) (a : Fin d) : (stepPerm w).SameCycle (0, (path i).symm a) (i,a) := by
      refine ⟨(i.val : ℤ), ?_⟩
      rw [zpow_natCast, ← (stepPerm w).iterate_eq_pow]
      change (step w)^[i.val] _ = _
      simpa [path] using iterate_step w ((path i).symm a) i.val
    obtain ⟨n, hn⟩ := (h.2 (Set.mem_univ ((path i).symm x)) (Set.mem_univ ((path j).symm y))).exists_nat_pow_eq
    have mid : (stepPerm w).SameCycle (0,(path i).symm x) (0,(path j).symm y) := by
      exact ⟨(((r+1)*n : ℕ) : ℤ), by rw [zpow_natCast, tours, hn]⟩
    exact (reach i x).symm.trans (mid.trans (reach j y))

private theorem full_cycle_iff {d : ℕ} (hd : 2 ≤ d) (g : Equiv.Perm (Fin d)) :
    g.cycleType = {d} ↔ g.IsCycleOn Set.univ := by
  classical
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  constructor
  · intro h
    have hc : g.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [h]; simp)
    have hs : g.support = Finset.univ := g.support.eq_univ_of_card (by rw [← g.sum_cycleType, h]; simp)
    have hu := hc.isCycleOn
    rw [← g.coe_support_eq_set_support, hs, Finset.coe_univ] at hu
    exact hu
  · intro h
    have hc : g.IsCycle := Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr
      ⟨Set.univ, Set.nontrivial_univ, h, fun _ _ => Set.mem_univ _⟩
    have hs : g.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a =>
      Equiv.Perm.mem_support.mpr (h.apply_ne Set.nontrivial_univ (Set.mem_univ a))
    rw [hc.cycleType, hs, Finset.card_univ, Fintype.card_fin]

/-- An arithmetic coset element for which the return on one fibre is a d-cycle. -/
abbrev CyclicReturn (d r : ℕ) :=
  {w : Coset d r // (traversal (r+1) w).cycleType = {d}}

/-- Fixing the first r edges and prescribing the return uniquely determines
the final edge, independently of the residue degree. -/
def returnEquiv (d r : ℕ) : CyclicReturn d r ≃
    {g : Equiv.Perm (Fin d) // g.cycleType = {d}} × (Fin r → Equiv.Perm (Fin d)) where
  toFun w := (⟨traversal (r+1) w.val, w.property⟩, Fin.init w.val)
  invFun a := ⟨Fin.snoc a.2 (a.1.val * (traversal r a.2)⁻¹), by simpa [traversal] using a.1.property⟩
  left_inv w := by
    apply Subtype.ext
    simp [traversal]
  right_inv a := by
    ext <;> simp [traversal]

/-- Exact class size in the arithmetic coset over a single residue orbit. -/
theorem card_cyclicReturn (d r : ℕ) (hd : 2 ≤ d) :
    Nat.card (CyclicReturn d r) = (d-1).factorial * d.factorial ^ r := by
  classical
  have hcyc : Nat.card {g : Equiv.Perm (Fin d) // g.cycleType = {d}} = (d-1).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa using Equiv.Perm.card_of_cycleType_singleton (α := Fin d) hd (by simp)
  rw [Nat.card_congr (returnEquiv d r), Nat.card_prod, hcyc, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_perm]

/-- The geometric fraction of simultaneous full returns is 1/∏ᵢdᵢ.
The formula permits independent and unequal label residue degrees rᵢ+1. -/
theorem joint_cycle_density {I : Type*} [Fintype I] (d r : I → ℕ) (hd : ∀ i, 2 ≤ d i) :
    Nat.card ((i : I) → CyclicReturn (d i) (r i)) * ∏ i, d i =
      Nat.card ((i : I) → Coset (d i) (r i)) := by
  classical
  rw [Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [card_cyclicReturn _ _ (hd i), Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_perm, pow_succ]
  have he := Nat.mul_factorial_pred (show d i ≠ 0 by have := hd i; omega)
  rw [← he]
  ring

/-- Joint density for the transitive arithmetic permutations themselves. -/
theorem joint_transitive_density {I : Type*} [Fintype I] (d r : I → ℕ) (hd : ∀ i, 2 ≤ d i) :
    Nat.card ((i : I) → {w : Coset (d i) (r i) // (stepPerm w).IsCycleOn Set.univ}) *
      ∏ i, d i = Nat.card ((i : I) → Coset (d i) (r i)) := by
  have h (i : I) (w : Coset (d i) (r i)) :
      (stepPerm w).IsCycleOn Set.univ ↔ (traversal _ w).cycleType = {d i} :=
    (step_isCycleOn_iff w).trans (full_cycle_iff (hd i) _).symm
  rw [Nat.card_congr (Equiv.piCongrRight (fun i => Equiv.subtypeEquivRight (h i)))]
  exact joint_cycle_density d r hd

/-- The fixed arithmetic coset inside the symmetric group on all sheets.
Its permutations induce +1 on the residue embeddings. -/
abbrev OverRotation (d r : ℕ) :=
  {g : Equiv.Perm (Fin (r+1) × Fin d) // ∀ v, (g v).1 = v.1 + 1}

private def fibreEdge {d r : ℕ} (g : OverRotation d r) (i : Fin (r+1)) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun x => (g.val (i,x)).2) <| by
    constructor
    · intro x y h
      exact congrArg Prod.snd (g.val.injective (Prod.ext ((g.property (i,x)).trans
        (g.property (i,y)).symm) h))
    · intro y
      obtain ⟨⟨j,x⟩, h⟩ := g.val.surjective (i+1,y)
      have hj : j+1 = i+1 := (g.property (j,x)).symm.trans (congrArg Prod.fst h)
      have : j = i := add_right_cancel hj
      subst j
      exact ⟨x, congrArg Prod.snd h⟩

/-- Edge choices parametrize *all* permutations above the residue rotation. -/
def overRotationEquiv (d r : ℕ) : Coset d r ≃ OverRotation d r where
  toFun w := ⟨stepPerm w, fun _ => rfl⟩
  invFun g := fibreEdge g
  left_inv _ := by ext; rfl
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,x⟩
    exact Prod.ext (g.property (i,x)).symm rfl

/-- Entin's main-term class ratio as the cardinality of actual single-cycle
permutations in the arithmetic coset of the product of symmetric groups. -/
theorem joint_coset_density {I : Type*} [Fintype I] (d r : I → ℕ) (hd : ∀ i, 2 ≤ d i) :
    Nat.card ((i : I) → {g : OverRotation (d i) (r i) // g.val.IsCycleOn Set.univ}) *
      ∏ i, d i = Nat.card ((i : I) → OverRotation (d i) (r i)) := by
  let e (i : I) := overRotationEquiv (d i) (r i)
  have good (i : I) : {w : Coset (d i) (r i) // (stepPerm w).IsCycleOn Set.univ} ≃
      {g : OverRotation (d i) (r i) // g.val.IsCycleOn Set.univ} :=
    (e i).subtypeEquiv fun _ => Iff.rfl
  rw [← Nat.card_congr (Equiv.piCongrRight good), ← Nat.card_congr (Equiv.piCongrRight e)]
  exact joint_transitive_density d r hd

end Coset

end
end HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusDensity
