import HereditaryAtomicity.PrimeCounterexample.MixedFrameGroup
import HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusDensity

/-! # The centralizer of a full cycle above a rotating label

Evaluating at one sheet identifies the commuting label-preserving permutations
with the fibre of that sheet. Consequently the centralizer has the geometric
sheet degree for each label orbit, independently of its residue degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open MixedFrobeniusDensity
open Fin.NatCast

private theorem commute_pow_apply {A : Type*} {s t : Equiv.Perm A}
    (hc : Commute s t) (j : ℕ) (x : A) : s ((t ^ j) x) = (t ^ j) (s x) :=
  congrArg (fun f : Equiv.Perm A => f x) (hc.pow_right j).eq

/-- A commuting label-preserving permutation is determined by the image of
one sheet, and every sheet with that label is attained. This also applies to a
singleton sheet fibre or a singleton label orbit. -/
theorem bijective_centralizer_evaluation {A S : Type*} [Finite A]
    (lab : A → S) (τ : Equiv.Perm A) (hfull : τ.IsCycleOn Set.univ)
    (hlabels : ∀ x y, lab x = lab y → lab (τ x) = lab (τ y)) (a : A) :
    Function.Bijective (fun c : frameCentralizer lab τ =>
      (⟨c.val a, c.property.1 a⟩ : {x : A // lab x = lab a})) := by
  have reach (x : A) : ∃ j : ℕ, (τ ^ j) a = x :=
    (hfull.2 (Set.mem_univ a) (Set.mem_univ x)).exists_nat_pow_eq
  have comm (c : frameCentralizer lab τ) : Commute c.val τ :=
    Subgroup.mem_centralizer_singleton_iff.mp c.property.2
  constructor
  · intro c d h
    have h' : c.val a = d.val a := congrArg Subtype.val h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨j, rfl⟩ := reach x
    rw [commute_pow_apply (comm c), commute_pow_apply (comm d), h']
  · intro x
    obtain ⟨j, hj⟩ := reach x.val
    have hp (m : ℕ) (y z : A) (h : lab y = lab z) :
        lab ((τ ^ m) y) = lab ((τ ^ m) z) := by
      induction m with
      | zero => simpa using h
      | succ m ih =>
        simp only [pow_succ', Equiv.Perm.mul_apply]
        exact hlabels _ _ ih
    have hvertical : τ ^ j ∈ verticalPerm lab := by
      intro z
      obtain ⟨m, rfl⟩ := reach z
      rw [commute_pow_apply ((Commute.refl τ).pow_left j), hj]
      exact hp m x.val a x.property
    refine ⟨⟨τ ^ j, hvertical, Subgroup.mem_centralizer_singleton_iff.mpr
      ((Commute.refl τ).pow_left j).eq⟩, Subtype.ext hj⟩

/-- For any transitive lift of the residue rotation, the centralizer inside
the product of the geometric symmetric groups has order exactly d. -/
theorem card_centralizer_overRotation {d r : ℕ} (hd : 0 < d)
    (g : OverRotation d r) (hfull : g.val.IsCycleOn Set.univ) :
    Nat.card (frameCentralizer Prod.fst g.val) = d := by
  let a : Fin (r+1) × Fin d := (0, ⟨0, hd⟩)
  have hlabels (x y : Fin (r+1) × Fin d) (h : x.1 = y.1) :
      (g.val x).1 = (g.val y).1 := by rw [g.property x, g.property y, h]
  let e : {x : Fin (r+1) × Fin d // x.1 = a.1} ≃ Fin d :=
    ⟨fun x => x.val.2, fun j => ⟨(a.1,j),rfl⟩, fun x => Subtype.ext (Prod.ext x.property.symm rfl),
      fun _ => rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _
    (bijective_centralizer_evaluation Prod.fst g.val hfull hlabels a)), Nat.card_congr e,
    Nat.card_fin]

/-- Forwarding the concrete first-return test to the centralizer count. -/
theorem card_centralizer_step {d r : ℕ} (hd : 0 < d) (w : Coset d r)
    (hfull : (traversal (r+1) w).IsCycleOn Set.univ) :
    Nat.card (frameCentralizer Prod.fst (stepPerm w)) = d :=
  card_centralizer_overRotation hd (overRotationEquiv d r w) ((step_isCycleOn_iff w).mpr hfull)

/-- For distinct label orbits the geometric deck groups act independently.
The common class denominator is the product of the geometric sheet degrees. -/
theorem card_joint_centralizer {I : Type*} [Fintype I] (d r : I → ℕ)
    (hd : ∀ i, 0 < d i) (g : (i : I) → OverRotation (d i) (r i))
    (hfull : ∀ i, (g i).val.IsCycleOn Set.univ) :
    Nat.card ((i : I) → frameCentralizer Prod.fst (g i).val) = ∏ i, d i := by
  classical
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_centralizer_overRotation (hd i) (g i) (hfull i)

section LabelUnions

variable {I : Type*} {A S : I → Type*}

/-- The orbit index is part of the residue label on a disjoint union. -/
def sigmaLabel (lab : (i : I) → A i → S i) (z : Σ i, A i) : Σ i, S i :=
  ⟨z.1, lab z.1 z.2⟩

private theorem exists_component {i : I} (z : Σ j, A j) (hz : z.1 = i) :
    ∃ a : A i, Sigma.mk i a = z := by
  obtain ⟨j, b⟩ := z
  cases hz
  exact ⟨b, rfl⟩

/-- A permutation preserving each orbit index is given by independent
permutations of the individual orbit blocks. -/
theorem exists_sigmaPerm (h : Equiv.Perm (Σ i, A i)) (hv : ∀ a, (h a).1 = a.1) :
    ∃ c : (i : I) → Equiv.Perm (A i), Equiv.Perm.sigmaCongrRight c = h := by
  classical
  have he (i : I) (a : A i) := exists_component (h ⟨i, a⟩) (hv ⟨i, a⟩)
  choose φ hφ using he
  have hb (i : I) : Function.Bijective (φ i) := by
    constructor
    · intro a b hab
      apply sigma_mk_injective (β := A) (i := i)
      apply h.injective
      rw [← hφ, ← hφ, hab]
    · intro b
      obtain ⟨z, hz⟩ := h.surjective ⟨i, b⟩
      obtain ⟨a, rfl⟩ := exists_component z ((hv z).symm.trans (congrArg Sigma.fst hz))
      exact ⟨a, sigma_mk_injective ((hφ i a).trans hz)⟩
  refine ⟨fun i => Equiv.ofBijective (φ i) (hb i), ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  exact hφ i a

theorem sigmaPerm_vertical_iff (lab : (i : I) → A i → S i) (c : (i : I) → Equiv.Perm (A i)) :
    Equiv.Perm.sigmaCongrRight c ∈ verticalPerm (sigmaLabel lab) ↔
      ∀ i, c i ∈ verticalPerm (lab i) := by
  constructor
  · intro h i a
    exact sigma_mk_injective (h ⟨i, a⟩)
  · rintro h ⟨i, a⟩
    exact congrArg (Sigma.mk i) (h i a)

theorem sigmaPerm_centralizes_iff (c τ : (i : I) → Equiv.Perm (A i)) :
    Equiv.Perm.sigmaCongrRight c ∈ Subgroup.centralizer {Equiv.Perm.sigmaCongrRight τ} ↔
      ∀ i, c i ∈ Subgroup.centralizer {τ i} := by
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h i
    apply Equiv.ext
    intro a
    exact sigma_mk_injective (Equiv.congr_fun h ⟨i, a⟩)
  · intro h
    apply Equiv.ext
    rintro ⟨i, a⟩
    exact congrArg (Sigma.mk i) (Equiv.congr_fun (h i) a)

/-- The actual vertical centralizer on the disjoint union decomposes into the
vertical centralizers of its orbits. -/
noncomputable def sigmaCentralizerEquiv (lab : (i : I) → A i → S i)
    (τ : (i : I) → Equiv.Perm (A i)) :
    ((i : I) → frameCentralizer (lab i) (τ i)) ≃
      frameCentralizer (sigmaLabel lab) (Equiv.Perm.sigmaCongrRight τ) := by
  let f (c : (i : I) → frameCentralizer (lab i) (τ i)) :
      frameCentralizer (sigmaLabel lab) (Equiv.Perm.sigmaCongrRight τ) :=
    ⟨Equiv.Perm.sigmaCongrRight (fun i => (c i).val),
      (sigmaPerm_vertical_iff ..).mpr (fun i => (c i).property.1),
      (sigmaPerm_centralizes_iff ..).mpr (fun i => (c i).property.2)⟩
  apply Equiv.ofBijective f
  constructor
  · intro c c' h
    have he : (fun i => (c i).val) = (fun i => (c' i).val) :=
      Equiv.Perm.sigmaCongrRightHom_injective (β := A) (congrArg Subtype.val h)
    exact funext fun i => Subtype.ext (congrFun he i)
  · intro h
    obtain ⟨c, hc⟩ := exists_sigmaPerm h.val fun a => congrArg (Sigma.fst (β := S)) (h.property.1 a)
    have hv := (sigmaPerm_vertical_iff lab c).mp (hc ▸ h.property.1)
    have ht := (sigmaPerm_centralizes_iff c τ).mp (hc ▸ h.property.2)
    exact ⟨fun i => ⟨c i, hv i, ht i⟩, Subtype.ext hc⟩

/-- Across unequal residue orbits the centralizer in the full label-preserving
sheet group has the product of the geometric degrees as its cardinality. -/
theorem card_total_centralizer [Fintype I] (d r : I → ℕ) (hd : ∀ i, 0 < d i)
    (g : (i : I) → OverRotation (d i) (r i)) (hfull : ∀ i, (g i).val.IsCycleOn Set.univ) :
    Nat.card (frameCentralizer (sigmaLabel (fun i => @Prod.fst (Fin (r i+1)) (Fin (d i))))
      (Equiv.Perm.sigmaCongrRight (fun i => (g i).val))) = ∏ i, d i := by
  rw [← Nat.card_congr (sigmaCentralizerEquiv _ _)]
  exact card_joint_centralizer d r hd g hfull

end LabelUnions

end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
