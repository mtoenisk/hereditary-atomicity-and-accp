import HereditaryAtomicity.PrimeCounterexample.MixedRotationConjugacy
import HereditaryAtomicity.PrimeCounterexample.MixedJointRotation

/-! # Exact twisted root-frame count for simultaneous irreducibility

For a family of monic separable polynomials on a finite parameter set, suppose
the geometric roots are partitioned into equally sized label fibres and
Frobenius rotates the labels. The number of solutions of the full-cycle
twisted root-frame equations is the number of simultaneously irreducible
specializations times the product of the geometric degrees.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial MixedFrobeniusDensity
open scoped Polynomial
open Fin.NatCast

/-- On the actual disjoint union of all sheets, the prescribed class is
exactly the set of rotations transitive on each orbit. -/
theorem joint_verticallyConjugate_iff_full {I : Type*} (d r : I → ℕ)
    (τ g : (i : I) → OverRotation (d i) (r i)) (ht : ∀ i, (τ i).val.IsCycleOn Set.univ) :
    VerticallyConjugate (sigmaLabel (fun i => @Prod.fst (Fin (r i+1)) (Fin (d i))))
      (Equiv.Perm.sigmaCongrRight (fun i => (τ i).val))
      (Equiv.Perm.sigmaCongrRight (fun i => (g i).val)) ↔
      ∀ i, (g i).val.IsCycleOn Set.univ :=
  (sigmaPerm_verticallyConjugate_iff ..).trans
    (forall_congr' fun i => verticallyConjugate_iff_full (τ i) (g i) (ht i))

/-- A renumbering between different underlying root sets preserves transitivity. -/
theorem full_permCongr_iff {A B : Type*} (e : A ≃ B) (F : Equiv.Perm A) :
    (e.permCongr F).IsCycleOn Set.univ ↔ F.IsCycleOn Set.univ := by
  have hpow (n : ℤ) (a : A) : (e.permCongr F ^ n) (e a) = e ((F ^ n) a) := by
    change ((e.permCongrHom F) ^ n) (e a) = _
    rw [← map_zpow]
    change e ((F ^ n) (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  constructor
  · intro h
    refine ⟨F.bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨n, hn⟩ := h.2 (Set.mem_univ (e x)) (Set.mem_univ (e y))
    exact ⟨n, e.injective ((hpow n x).symm.trans hn)⟩
  · intro h
    refine ⟨(e.permCongr F).bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    obtain ⟨n, hn⟩ := h.2 (Set.mem_univ a) (Set.mem_univ b)
    exact ⟨n, (hpow n a).trans (congrArg e hn)⟩

section RootCount

variable {k L : Type*} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]

/-- The root Frobenius belongs to the prescribed residue rotation if it
advances the label of each root by one. -/
noncomputable def rootOverRotation {P : k[X]} {d r : ℕ} {μ : P.rootSet L → Fin (r+1)}
    (u : Frame (@Prod.fst (Fin (r+1)) (Fin d)) μ)
    (hrot : ∀ y, μ (rootFrobenius P y) = μ y + 1) : OverRotation d r :=
  ⟨inFrame u (rootFrobenius P), fun a => by
    change (u.val.symm (rootFrobenius P (u.val a))).1 = a.1 + 1
    rw [← u.property, u.val.apply_symm_apply, hrot, u.property]⟩

/-- The literal q-power equations for a labelled numbering are equivalent to
intertwining arithmetic Frobenius. -/
private def rootFrameOneEquiv {P : k[X]} {A S : Type*} (lab : A → S) (μ : P.rootSet L → S)
    (τ : Equiv.Perm A) :
    TwistedRootFrame P lab μ τ 1 ≃ TwistedFrame lab μ τ (rootFrobenius P) :=
  Equiv.subtypeEquivRight fun e => by
    have hpow (a : A) : (rootFrobenius P (e.val a) : L) = (e.val a : L) ^ Nat.card k := by
      change (e.val a : L) ^ Fintype.card k = _
      rw [Fintype.card_eq_nat_card]
    constructor
    · intro h a
      apply Subtype.ext
      exact (hpow a).trans (by simpa only [pow_one] using h a)
    · intro h a
      rw [pow_one, ← hpow]
      exact congrArg Subtype.val (h a)

/-- The twisted root frames above a separable specialization have geometric
degree d if the polynomial is irreducible, and their fibre is empty otherwise. -/
theorem card_cyclic_rootFrames (P : k[X]) (hm : P.Monic) (hp : 0 < P.natDegree)
    (hs : P.Separable) (hsp : (P.map (algebraMap k L)).Splits) {d r : ℕ} (hd : 0 < d)
    (μ : P.rootSet L → Fin (r+1)) (u : Frame (@Prod.fst (Fin (r+1)) (Fin d)) μ)
    (hrot : ∀ y, μ (rootFrobenius P y) = μ y + 1)
    (τ : OverRotation d r) (ht : τ.val.IsCycleOn Set.univ) :
    Nat.card (TwistedRootFrame P Prod.fst μ τ.val 1) =
      @ite ℕ (Irreducible P) (Classical.propDecidable _) d 0 := by
  classical
  rw [Nat.card_congr (rootFrameOneEquiv Prod.fst μ τ.val)]
  let g := rootOverRotation u hrot
  have hg : g.val.IsCycleOn Set.univ ↔ (rootFrobenius (L := L) P).IsCycleOn Set.univ :=
    full_permCongr_iff u.val.symm _
  have hnon : Nonempty (TwistedFrame Prod.fst μ τ.val (rootFrobenius P)) ↔ Irreducible P :=
    (twisted_nonempty_iff u τ.val _).trans ((verticallyConjugate_iff_full τ g ht).trans
      (hg.trans (irreducible_iff_rootFrobenius_isCycleOn hm hp hs hsp).symm))
  split
  · next hi =>
    obtain ⟨e⟩ := hnon.mpr hi
    rw [Nat.card_congr (twistEquivCentralizer e), card_centralizer_overRotation hd τ ht]
  · next hi =>
    have : IsEmpty (TwistedFrame Prod.fst μ τ.val (rootFrobenius P)) :=
      not_nonempty_iff.mp (hi ∘ hnon.mp)
    exact Nat.card_of_isEmpty

end RootCount

/-- Sum the sizes of independent parameter fibres when each successful
test has a prescribed multiplicity and each unsuccessful test has empty fibre. -/
theorem card_joint_fibres {X I : Type*} [Fintype X] [Fintype I]
    (T : X → I → Type*) [∀ x i, Finite (T x i)] (good : X → I → Prop) (d : I → ℕ)
    (hf : ∀ x i, Nat.card (T x i) = @ite ℕ (good x i) (Classical.propDecidable _) (d i) 0) :
    Nat.card ((x : X) × ((i : I) → T x i)) = Nat.card {x : X // ∀ i, good x i} * ∏ i, d i := by
  classical
  rw [Nat.card_sigma]
  simp_rw [Nat.card_pi]
  calc
    _ = ∑ x : X, if ∀ i, good x i then ∏ i, d i else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [hf]
      split_ifs with hx
      · simp [hx]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact simultaneous count, allowing the splitting overfield, residue
degree and sheet degree to vary across orbits and specializations. -/
theorem card_joint_irreducible_rootFrames {k X I : Type*} [Fintype X] [Fintype I]
    [Field k] [Fintype k] (P : X → I → k[X]) (L : X → I → Type*) [∀ x i, Field (L x i)]
    [∀ x i, Fintype (L x i)] [∀ x i, Algebra k (L x i)]
    (hm : ∀ x i, (P x i).Monic) (hp : ∀ x i, 0 < (P x i).natDegree)
    (hs : ∀ x i, (P x i).Separable) (hsp : ∀ x i, ((P x i).map (algebraMap k (L x i))).Splits)
    (d r : I → ℕ) (hd : ∀ i, 0 < d i)
    (μ : ∀ x i, (P x i).rootSet (L x i) → Fin (r i+1))
    (u : ∀ x i, Frame (@Prod.fst (Fin (r i+1)) (Fin (d i))) (μ x i))
    (hrot : ∀ x i y, μ x i (rootFrobenius (P x i) y) = μ x i y + 1) :
    Nat.card ((x : X) × ((i : I) →
      TwistedRootFrame (P x i) Prod.fst (μ x i) (cyclicRotation (d i) (r i)).val 1)) =
      Nat.card {x : X // ∀ i, Irreducible (P x i)} * ∏ i, d i := by
  apply card_joint_fibres
  exact fun x i => card_cyclic_rootFrames (P x i) (hm x i) (hp x i) (hs x i) (hsp x i)
    (hd i) (μ x i) (u x i) (hrot x i) (cyclicRotation (d i) (r i)) (cyclicRotation_full _ _)

end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
