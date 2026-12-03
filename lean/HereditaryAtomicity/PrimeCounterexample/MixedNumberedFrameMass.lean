import HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusDensity

/-! # Frobenius mass of numberings on a joint discriminant open

An arbitrary numbering of every specialized factor determines the unique
tuple of permutations describing Frobenius in those numbers. Summing over
these permutations counts every numbering once. -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedNumberedFrameMass
open scoped Classical
open Equiv MixedFrobeniusDensity

variable {I C : Type*} [Fintype I] [Fintype C] (r d : I → ℕ)
abbrev Twists := (i : I) → Coset (d i) (r i)
abbrev Numberings (Y : C → (i : I) → Fin (r i + 1) → Type*) (c : C) :=
  (s : (i : I) × Fin (r i+1)) → Fin (d s.1) ≃ Y c s.1 s.2
abbrev Compatible (Y : C → (i : I) → Fin (r i + 1) → Type*)
    (F : ∀ c i j, Y c i j ≃ Y c i (j+1)) (v : Twists r d) (c : C) :=
  {u : Numberings r d Y c // ∀ i j x, F c i j (u ⟨i,j⟩ x) = u ⟨i,j+1⟩ (v i j x)}

variable (Y : C → (i : I) → Fin (r i + 1) → Type*)
    (F : ∀ c i j, Y c i j ≃ Y c i (j+1))

/-- All Frobenius-compatible numberings, summed over the possible arithmetic
permutations, correspond to unconstrained numberings. -/
def forgetTwist :
    ((v : Twists r d) × ((c : C) × Compatible r d Y F v c)) ≃
    ((c : C) × Numberings r d Y c) where
  toFun t := ⟨t.2.1,t.2.2.val⟩
  invFun t := ⟨fun i j => ((t.2 ⟨i,j⟩).trans (F t.1 i j)).trans (t.2 ⟨i,j+1⟩).symm,
    t.1,t.2,fun i j x => ((t.2 ⟨i,j+1⟩).apply_symm_apply _).symm⟩
  left_inv := by
    rintro ⟨v,c,u,hu⟩
    have he : (fun i j => ((u ⟨i,j⟩).trans (F c i j)).trans (u ⟨i,j+1⟩).symm) = v := by
      funext i j
      apply Equiv.ext
      intro x
      exact (u ⟨i,j+1⟩).symm_apply_eq.mpr (hu i j x)
    exact Sigma.ext he (by cases he; rfl)
  right_inv _ := rfl

/-- Choosing one reference numbering identifies all numberings with the
product of symmetric groups on the individual sheets. -/
def numberingsEquiv {c : C} (w : Numberings r d Y c) :
    Numberings r d Y c ≃ Twists r d where
  toFun u := fun i j => (u ⟨i,j⟩).trans (w ⟨i,j⟩).symm
  invFun v := fun s => (v s.1 s.2).trans (w s)
  left_inv u := by funext s; ext x; simp
  right_inv v := by funext i j; ext x; simp

theorem sum_card_numberedFrames [∀ c i j, Finite (Y c i j)]
    (w : ∀ c, Nonempty (Numberings r d Y c)) :
    ∑ v : Twists r d, Nat.card ((c : C) × Compatible r d Y F v c) =
      Fintype.card (Twists r d) * Nat.card C := by
  rw [← Nat.card_sigma, Nat.card_congr (forgetTwist r d Y F), Nat.card_sigma]
  have h (c : C) : Nat.card (Numberings r d Y c) = Nat.card (Twists r d) :=
    Nat.card_congr (numberingsEquiv r d Y (w c).some)
  simp [h, Nat.card_eq_fintype_card, Nat.mul_comm]

end HereditaryAtomicity.PrimeCounterexample.MixedNumberedFrameMass
