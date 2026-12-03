import HereditaryAtomicity.PrimeCounterexample.MixedFrameGroup
import HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusDensity

/-! # Counting label-preserving Frobenius frames

A point of the ordered sheet cover is a bijection from a labelled sheet set
to geometric roots that respects their residue labels. Fixing such a point
under twisted Frobenius amounts to conjugating its chosen permutation to the
root Frobenius by an element preserving every label. If the fibre is nonempty,
its size is the order of the centralizer in this label-preserving group.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Equiv
noncomputable section

variable {A Y S : Type*}

/-- A numbering of the roots compatible with the prescribed residue labels. -/
abbrev Frame (lab : A → S) (μ : Y → S) := {e : A ≃ Y // ∀ a, μ (e a) = lab a}

/-- The numbering intertwines the specified arithmetic permutation and the
Frobenius on the geometric sheets. -/
abbrev TwistedFrame (lab : A → S) (μ : Y → S) (τ : Perm A) (F : Perm Y) :=
  {e : Frame lab μ // ∀ a, F (e.val a) = e.val (τ a)}

/-- The permutation written in a chosen reference frame. -/
def inFrame {lab : A → S} {μ : Y → S} (u : Frame lab μ) (F : Perm Y) : Perm A :=
  (u.val.trans F).trans u.val.symm

/-- Changing a reference frame can only conjugate the arithmetic permutation
by a permutation preserving every residue label. -/
def VerticallyConjugate (lab : A → S) (τ g : Perm A) : Prop :=
  ∃ h ∈ verticalPerm lab, h * τ * h⁻¹ = g

private theorem lab_diff {lab : A → S} {μ : Y → S} (u e : Frame lab μ) (a : A) :
    lab (u.val.symm (e.val a)) = lab a := by
  rw [← u.property (u.val.symm (e.val a)), u.val.apply_symm_apply, e.property]

theorem twisted_nonempty_iff {lab : A → S} {μ : Y → S} (u : Frame lab μ)
    (τ : Perm A) (F : Perm Y) :
    Nonempty (TwistedFrame lab μ τ F) ↔ VerticallyConjugate lab τ (inFrame u F) := by
  constructor
  · rintro ⟨e⟩
    let h : Perm A := e.val.val.trans u.val.symm
    refine ⟨h, lab_diff u e.val, ?_⟩
    ext a
    apply u.val.injective
    change u.val (u.val.symm (e.val.val (τ (e.val.val.symm (u.val a))))) =
      u.val (u.val.symm (F (u.val a)))
    rw [u.val.apply_symm_apply, u.val.apply_symm_apply, ← e.property, e.val.val.apply_symm_apply]
  · rintro ⟨h, hl, he⟩
    refine ⟨⟨⟨h.trans u.val, fun a => (u.property (h a)).trans (hl a)⟩, fun a => ?_⟩⟩
    have hh := DFunLike.congr_fun he (h a)
    change h (τ (h.symm (h a))) = u.val.symm (F (u.val (h a))) at hh
    rw [h.symm_apply_apply] at hh
    exact (u.val.eq_symm_apply.mp hh).symm

/-- With one twisted frame fixed, the entire fibre consists of its translates
by the centralizer in the geometric permutation group. -/
def twistEquivCentralizer {lab : A → S} {μ : Y → S} {τ : Perm A} {F : Perm Y}
    (u : TwistedFrame lab μ τ F) : TwistedFrame lab μ τ F ≃ frameCentralizer lab τ where
  toFun e :=
    ⟨e.val.val.trans u.val.val.symm, lab_diff u.val e.val, by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      ext a
      apply u.val.val.injective
      change u.val.val (u.val.val.symm (e.val.val (τ a))) =
        u.val.val (τ (u.val.val.symm (e.val.val a)))
      rw [u.val.val.apply_symm_apply, ← u.property, u.val.val.apply_symm_apply, e.property]⟩
  invFun h :=
    ⟨⟨h.val.trans u.val.val, fun a => (u.val.property (h.val a)).trans (h.property.1 a)⟩,
      fun a => by
        have hh := DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp h.property.2) a
        change F (u.val.val (h.val a)) = u.val.val (h.val (τ a))
        rw [u.property]
        exact congrArg u.val.val hh.symm⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    exact u.val.val.apply_symm_apply _
  right_inv h := by
    apply Subtype.ext
    ext a
    exact u.val.val.symm_apply_apply _

private def sumNonemptyEquiv {I C : Type*} (X : I → Type*) (e : ∀ i : {i // Nonempty (X i)}, X i ≃ C) :
    ((i : I) × X i) ≃ {i // Nonempty (X i)} × C where
  toFun x := (⟨x.1, ⟨x.2⟩⟩, e ⟨x.1, ⟨x.2⟩⟩ x.2)
  invFun y := ⟨y.1.val, (e y.1).symm y.2⟩
  left_inv := by rintro ⟨i, a⟩; simp
  right_inv := by rintro ⟨⟨i, h⟩, c⟩; simp

/-- Exact count over all parameter values, for the restricted conjugacy
class of a possibly label-rotating arithmetic permutation. -/
theorem card_parameter_twists {I : Type*} (Y : I → Type*) (lab : A → S)
    (μ : ∀ i, Y i → S) (u : ∀ i, Frame lab (μ i)) (F : ∀ i, Perm (Y i)) (τ : Perm A) :
    Nat.card ((i : I) × TwistedFrame lab (μ i) τ (F i)) =
      Nat.card {i : I // VerticallyConjugate lab τ (inFrame (u i) (F i))} *
        Nat.card (frameCentralizer lab τ) := by
  let X (i : I) := TwistedFrame lab (μ i) τ (F i)
  have hcard := Nat.card_congr (sumNonemptyEquiv X (fun i => twistEquivCentralizer i.property.some))
  rw [Nat.card_prod] at hcard
  rw [hcard]
  exact congrArg (· * Nat.card (frameCentralizer lab τ)) (Nat.card_congr
    (Equiv.subtypeEquivRight fun i => twisted_nonempty_iff (u i) τ (F i)))

section Roots

open Polynomial MixedFrobeniusDensity

variable {k L I : Type*} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]

/-- Twisted geometric frames of the roots after n iterations of the actual
finite-field Frobenius. Their defining condition is an equality in L. -/
abbrev TwistedRootFrame (P : k[X]) (lab : A → S) (μ : P.rootSet L → S) (τ : Perm A) (n : ℕ) :=
  {e : Frame lab μ // ∀ a, (e.val a : L) ^ (Nat.card k ^ n) = (e.val (τ a) : L)}

/-- For a family of finite-field specializations, count the solutions to
the literal q-power equations for every sheet, with its given residue label. -/
theorem card_root_frames (P : I → k[X]) (lab : A → S) (μ : ∀ i, (P i).rootSet L → S)
    (u : ∀ i, Frame lab (μ i)) (τ : Perm A) (n : ℕ) :
    Nat.card ((i : I) × TwistedRootFrame (P i) lab (μ i) τ n) =
      Nat.card {i : I // VerticallyConjugate lab τ
        (inFrame (u i) (rootFrobenius (L := L) (P i) ^ n))} * Nat.card (frameCentralizer lab τ) := by
  apply Eq.trans _ (card_parameter_twists (fun i => (P i).rootSet L) lab μ u
    (fun i => rootFrobenius (L := L) (P i) ^ n) τ)
  apply Nat.card_congr (Equiv.sigmaCongrRight fun i => Equiv.subtypeEquivRight fun e => ?_)
  constructor
  · intro h a
    exact Subtype.ext ((rootFrobenius_pow (P i) (e.val a) n).trans (h a))
  · intro h a
    exact (rootFrobenius_pow (P i) (e.val a) n).symm.trans (congrArg Subtype.val (h a))

end Roots
end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
