import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
import Mathlib.GroupTheory.Perm.Fin

/-! # Vertical conjugacy for sheets above a residue-field orbit

A change of frame on the initial label extends along all edges of the residue
rotation. It closes up at the last edge precisely when it intertwines the two
first-return permutations.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open MixedFrobeniusDensity Equiv Fin.NatCast

noncomputable section

variable {d r : ℕ}

/-- Transport from the initial fibre along the first n edges. -/
private def prefixPerm (w : Coset d r) (n : ℕ) : Perm (Fin d) :=
  traversal n fun i => w (i.val : Fin (r+1))

private theorem prefixPerm_succ (w : Coset d r) (n : ℕ) :
    prefixPerm w (n+1) = w (n : Fin (r+1)) * prefixPerm w n := rfl

private theorem prefixPerm_return (w : Coset d r) :
    prefixPerm w (r+1) = traversal (r+1) w := by
  unfold prefixPerm
  congr 1
  funext i
  simp

/-- Conjugacy in the geometric deck group is exactly ordinary conjugacy
of the two permutations obtained after one circuit of the residue labels. -/
theorem verticallyConjugate_step_iff (w v : Coset d r) :
    VerticallyConjugate Prod.fst (stepPerm w) (stepPerm v) ↔
      IsConj (traversal (r+1) w) (traversal (r+1) v) := by
  classical
  constructor
  · rintro ⟨h, hl, he⟩
    let e : Perm (Fin d) := Equiv.ofBijective (fun x => (h (0,x)).2) <|
      Finite.injective_iff_bijective.mp (fun x y hxy =>
        congrArg Prod.snd (h.injective (Prod.ext ((hl (0,x)).trans (hl (0,y)).symm) hxy)))
    have h0 (x : Fin d) : h (0,x) = (0,e x) := Prod.ext (hl _) rfl
    have hc : Function.Semiconj h (step w) (step v) :=
      fun a => DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp he) a
    refine isConj_iff.mpr ⟨e, mul_inv_eq_iff_eq_mul.mpr ?_⟩
    apply Equiv.ext
    intro x
    have hx := hc.iterate_right (r+1) (0,x)
    rw [first_return, h0, h0, first_return] at hx
    exact congrArg Prod.snd hx
  · intro h
    obtain ⟨e, he⟩ := isConj_iff.mp h
    let f (n : ℕ) := prefixPerm v n * e * (prefixPerm w n)⁻¹
    have hclose : f (r+1) = f 0 := by
      change prefixPerm v (r+1) * e * (prefixPerm w (r+1))⁻¹ = 1 * e * 1⁻¹
      rw [prefixPerm_return, prefixPerm_return, ← mul_inv_eq_iff_eq_mul.mp he]
      simp [mul_assoc]
    have hf (i : Fin (r+1)) : f (i+1).val = f (i.val+1) := by
      rw [Fin.val_add_one]
      split
      next h => subst i; exact hclose.symm
      next => rfl
    have hedge (i : Fin (r+1)) : f (i+1).val * w i = v i * f i.val := by
      rw [hf]
      change prefixPerm v (i.val+1) * e * (prefixPerm w (i.val+1))⁻¹ * w i =
        v i * (prefixPerm v i.val * e * (prefixPerm w i.val)⁻¹)
      rw [prefixPerm_succ, prefixPerm_succ]
      simp [mul_assoc]
    refine ⟨Equiv.prodCongrRight (fun i : Fin (r+1) => f i.val), fun _ => rfl,
      mul_inv_eq_iff_eq_mul.mpr ?_⟩
    apply Equiv.ext
    rintro ⟨i,x⟩
    exact Prod.ext rfl (DFunLike.congr_fun (hedge i) x)

/-- The return of an arbitrary arithmetic permutation, expressed in the
standard numbering of its initial fibre. -/
def rotationReturn (g : OverRotation d r) : Perm (Fin d) :=
  traversal (r+1) ((overRotationEquiv d r).symm g)

theorem verticallyConjugate_overRotation_iff (g h : OverRotation d r) :
    VerticallyConjugate Prod.fst g.val h.val ↔ IsConj (rotationReturn g) (rotationReturn h) := by
  obtain ⟨w,rfl⟩ := (overRotationEquiv d r).surjective g
  obtain ⟨v,rfl⟩ := (overRotationEquiv d r).surjective h
  simp only [rotationReturn, Equiv.symm_apply_apply]
  exact verticallyConjugate_step_iff w v

private theorem isConj_of_full {A : Type*} [Fintype A] (s t : Perm A)
    (hs : s.IsCycleOn Set.univ) (ht : t.IsCycleOn Set.univ) : IsConj s t := by
  classical
  cases subsingleton_or_nontrivial A with
  | inl h => exact (Subsingleton.elim s t) ▸ IsConj.refl _
  | inr h =>
    have cycle (u : Perm A) (hu : u.IsCycleOn Set.univ) : u.IsCycle :=
      Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr
        ⟨Set.univ, Set.nontrivial_univ, hu, fun _ _ => Set.mem_univ _⟩
    have supp (u : Perm A) (hu : u.IsCycleOn Set.univ) : u.support = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x =>
        Equiv.Perm.mem_support.mpr (hu.apply_ne Set.nontrivial_univ (Set.mem_univ x))
    exact (cycle s hs).isConj (cycle t ht) (by rw [supp s hs, supp t ht])

/-- With one transitive lift specified, its vertical conjugacy class consists
of all transitive lifts, including one-sheet or one-label cases. -/
theorem verticallyConjugate_iff_full (g h : OverRotation d r) (hg : g.val.IsCycleOn Set.univ) :
    VerticallyConjugate Prod.fst g.val h.val ↔ h.val.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨c, _, he⟩
    rw [← he]
    simpa only [Set.image_univ_of_surjective c.surjective] using hg.conj (g := c)
  · intro hh
    obtain ⟨w,rfl⟩ := (overRotationEquiv d r).surjective g
    obtain ⟨v,rfl⟩ := (overRotationEquiv d r).surjective h
    exact (verticallyConjugate_step_iff w v).mpr
      (isConj_of_full _ _ ((step_isCycleOn_iff w).mp hg) ((step_isCycleOn_iff v).mp hh))

/-- A specified representative of the transitive arithmetic class. The first
r edges leave the geometric numbering unchanged; the last rotates all sheets. -/
def cyclicRotation (d r : ℕ) : OverRotation d r :=
  overRotationEquiv d r (Fin.snoc (fun _ => 1) (finRotate d))

theorem cyclicRotation_full (d r : ℕ) : (cyclicRotation d r).val.IsCycleOn Set.univ := by
  apply (step_isCycleOn_iff (Fin.snoc (fun _ => 1) (finRotate d))).mpr
  have hid (s : ℕ) : traversal s (fun _ => (1 : Perm (Fin d))) = 1 := by
    induction s with
    | zero => rfl
    | succ s ih => change 1 * traversal s (fun _ => (1 : Perm (Fin d))) = 1; rw [ih, one_mul]
  rw [traversal, Fin.snoc_last, Fin.init_snoc, hid, mul_one]
  match d with
  | 0 | 1 => exact Equiv.Perm.isCycleOn_of_subsingleton _ _
  | d+2 =>
    have hh := (isCycle_finRotate (n := d)).isCycleOn
    rwa [← Equiv.Perm.coe_support_eq_set_support, support_finRotate, Finset.coe_univ] at hh


end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
