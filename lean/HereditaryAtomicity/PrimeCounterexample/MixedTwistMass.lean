import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevCubics

/-! # Total number of frames over all arithmetic rotations

At each unramified parameter every frame records its own Frobenius
permutation. Summing over all permissible permutations counts every frame
exactly once, even when the fibres of an individual twist are empty.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Equiv MixedFrobeniusDensity
open scoped Classical
variable {A S Y : Type*}

abbrev ArithmeticCoset (lab : A → S) (ρ : S → S) :=
  {g : Perm A // ∀ a, lab (g a) = ρ (lab a)}

/-- Forgetting the permutation gives all ordinary frames. The inverse reads
Frobenius in the given frame. -/
def allTwistsEquiv (lab : A → S) (μ : Y → S) (ρ : S → S) (F : Perm Y)
    (hF : ∀ y, μ (F y) = ρ (μ y)) :
    ((g : ArithmeticCoset lab ρ) × TwistedFrame lab μ g.val F) ≃ Frame lab μ := by
  let perm (u : Frame lab μ) : ArithmeticCoset lab ρ := ⟨inFrame u F, fun a => by
    rw [← u.property]
    change μ (u.val (u.val.symm (F (u.val a)))) = _
    rw [u.val.apply_symm_apply, hF, u.property]⟩
  let f (s : (g : ArithmeticCoset lab ρ) × TwistedFrame lab μ g.val F) := s.2.val
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨g,u⟩ ⟨g',v⟩ huv
    change u.val = v.val at huv
    have hg : g = g' := by
      apply Subtype.ext
      ext a
      apply u.val.val.injective
      calc
        _ = F (u.val.val a) := (u.property a).symm
        _ = v.val.val (g'.val a) := huv ▸ v.property a
        _ = _ := huv ▸ rfl
    subst g'
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext huv))
  · intro u
    exact ⟨⟨perm u, u, fun a => (u.val.apply_symm_apply _).symm⟩, rfl⟩

/-- If one frame exists, the number of frames equals the size of the entire
arithmetic coset. This is a translation in a torsor, not a conjugacy count. -/
def frameEquivArithmeticCoset {lab : A → S} {μ : Y → S} (u : Frame lab μ)
    (ρ : S → S) (hρ : Function.Injective ρ) (F : Perm Y) (hF : ∀ y, μ (F y) = ρ (μ y)) :
    Frame lab μ ≃ ArithmeticCoset lab ρ where
  toFun w := ⟨(w.val.trans F).trans u.val.symm, fun a => by
    rw [← u.property]
    change μ (u.val (u.val.symm (F (w.val a)))) = _
    rw [u.val.apply_symm_apply, hF, w.property]⟩
  invFun g := ⟨(g.val.trans u.val).trans F.symm, fun a => by
    apply hρ
    change ρ (μ (F.symm (u.val (g.val a)))) = _
    rw [← hF, F.apply_symm_apply, u.property, g.property]⟩
  left_inv w := by apply Subtype.ext; ext a; simp
  right_inv g := by apply Subtype.ext; ext a; simp

theorem sum_card_twistedFrame [Finite A] [Finite Y] {lab : A → S} {μ : Y → S}
    (u : Frame lab μ) (ρ : S → S) (hρ : Function.Injective ρ) (F : Perm Y)
    (hF : ∀ y, μ (F y) = ρ (μ y)) [Fintype (ArithmeticCoset lab ρ)] :
    ∑ g : ArithmeticCoset lab ρ, Nat.card (TwistedFrame lab μ g.val F) =
      Nat.card (ArithmeticCoset lab ρ) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr ((allTwistsEquiv lab μ ρ F hF).trans (frameEquivArithmeticCoset u ρ hρ F hF))

/-- The mass identity for all joint twists over any finite parameter open. -/
theorem sum_joint_mass {I C : Type*} [Fintype I] [Fintype C]
    {G : I → Type*} [∀ i, Fintype (G i)]
    (T : C → (i : I) → G i → Type*) [∀ c i g, Finite (T c i g)]
    (h : ∀ i c, ∑ g, Nat.card (T c i g) = Nat.card (G i)) :
    ∑ g : (i : I) → G i, Nat.card ((c : C) × ((i : I) → T c i (g i))) =
      Nat.card C * Nat.card ((i : I) → G i) := by
  simp only [Nat.card_sigma, Nat.card_pi]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c : C, ∏ i, ∑ g, Nat.card (T c i g) :=
      Finset.sum_congr rfl fun c _ => (Fintype.prod_sum (fun i g => Nat.card (T c i g))).symm
    _ = _ := by simp [h, Nat.card_eq_fintype_card]

set_option maxHeartbeats 800000 in
/-- Sum over the simultaneous permutations and the actual squarefree cubic
parameters. The product of all frame multiplicities cancels the coset size. -/
theorem sum_card_cubicTwist {K I : Type*} [Field K] [Fintype K] [Fintype I]
    (O : I → (Polynomial (Polynomial K))) (d r : I → ℕ)
    (μ : (c : SquarefreeCubics O) → (i : I) → cubicRootSet O c.val i → Fin (r i+1))
    (frames : ∀ (c : SquarefreeCubics O) (i : I), Nonempty (Frame Prod.fst (Y := cubicRootSet O c.val i)
      (A := Fin (r i+1) × Fin (d i)) (μ c i)))
    (hF : ∀ (c : SquarefreeCubics O) (i : I) (x : cubicRootSet O c.val i), μ c i (splittingFrobenius ((O i).eval (MixedSpecialization.polynomial c.val)) x)
      = μ c i x + 1) :
    ∑ g : (i : I) → MixedFrobeniusDensity.OverRotation (d i) (r i), Nat.card (CubicTwist O d r μ g) =
      Nat.card (SquarefreeCubics O) * Nat.card ((i : I) → MixedFrobeniusDensity.OverRotation (d i) (r i)) := by
  classical
  let T (c : SquarefreeCubics O) (i : I) (g : MixedFrobeniusDensity.OverRotation (d i) (r i)) :=
    TwistedFrame Prod.fst (μ c i) g.val (splittingFrobenius ((O i).eval (MixedSpecialization.polynomial c.val)))
  have h (i : I) (c : SquarefreeCubics O) : ∑ g, Nat.card (T c i g) = Nat.card (MixedFrobeniusDensity.OverRotation (d i) (r i)) :=
    sum_card_twistedFrame (frames c i).some (fun j => j+1) (fun _ _ => add_right_cancel)
      _ (hF c i)
  let : Fintype (SquarefreeCubics O) := Fintype.ofFinite _
  let instT (c : SquarefreeCubics O) (i : I) (g : OverRotation (d i) (r i)) : Finite (T c i g) :=
    inferInstanceAs (Finite (TwistedFrame Prod.fst (μ c i) g.val _))
  exact sum_joint_mass T h

/-- Subtraction from the common torsor mass yields a lower estimate for each
twist. The two losses come from excluded parameters and from the upper
estimates on the other twists. -/
theorem half_main_of_mass {G : Type*} [Fintype G] (a : G) (count : G → ℕ)
    {main good excluded error : ℕ}
    (hmass : ∑ g, count g = Fintype.card G * good)
    (hgood : main ≤ good + excluded)
    (hupper : ∀ g, count g ≤ main + error)
    (hsmall : 2 * (Fintype.card G * excluded + (Fintype.card G - 1) * error) ≤ main) :
    main ≤ 2 * count a := by
  classical
  let S := Finset.univ.erase a
  have hc : S.card + 1 = Fintype.card G := Finset.card_erase_add_one (Finset.mem_univ a)
  have hcount : (∑ g ∈ S, count g) + count a = Fintype.card G * good :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ a)).trans hmass
  have hsum : ∑ g ∈ S, count g ≤ S.card * (main + error) := by
    simpa using Finset.sum_le_sum (s := S) (fun g _ => hupper g)
  have hprod := Nat.mul_le_mul_left (Fintype.card G) hgood
  rw [← hc, Nat.add_sub_cancel] at hsmall
  rw [← hc] at hcount hprod
  nlinarith

end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
