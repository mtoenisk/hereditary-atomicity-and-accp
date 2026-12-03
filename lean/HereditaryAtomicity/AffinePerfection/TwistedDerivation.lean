import HereditaryAtomicity.AffinePerfection.FrobeniusFilter
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Derivations on adjacent Frobenius levels

Frobenius identifies each level in a perfect overfield with the ordinary
field, and identifies scalars from the preceding level with p-th powers.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

variable {Ω : Type*} [Field Ω] (F : Subfield Ω) (p : ℕ) [ExpChar Ω p] [PerfectRing Ω p]

/-- The p^d-th power map identifies the d-th Frobenius level with the ordinary field. -/
def frobeniusLevelEquiv (d : ℕ) : frobeniusLevel F p d ≃+* F := by
  let e := iterateFrobeniusEquiv Ω p d
  exact
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun x => ⟨e.symm x.val, by
        change e (e.symm x.val) ∈ F
        simpa only [e.apply_symm_apply] using x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val)
      map_mul' := fun x y => Subtype.ext (e.map_mul x.val y.val) }

@[simp] theorem frobeniusLevelEquiv_apply_val (d : ℕ) (x : frobeniusLevel F p d) :
    (frobeniusLevelEquiv F p d x : Ω) = (x : Ω) ^ p ^ d := rfl

/-- Under the identification for level d + 1, the preceding level maps into
the ordinary p-th powers. -/
theorem frobeniusLevelEquiv_algebraMap (d : ℕ) (x : frobeniusLevel F p d) :
    let := frobeniusLevelAlgebra F p (Nat.le_succ d)
    frobeniusLevelEquiv F p (d + 1) (algebraMap _ _ x) = frobeniusLevelEquiv F p d x ^ p := by
  let := frobeniusLevelAlgebra F p (Nat.le_succ d)
  apply Subtype.ext
  change (x : Ω) ^ p ^ (d + 1) = ((x : Ω) ^ p ^ d) ^ p
  rw [pow_succ, pow_mul]

section Derivation

variable [CharP Ω p] {k : Type*} [Field k] [Algebra k F]

/-- Conjugate an ordinary derivation by the field equivalence to obtain a
derivation on level d + 1 over level d. -/
def frobeniusTwist (δ : Derivation k F F) (d : ℕ) :
    let := frobeniusLevelAlgebra F p (Nat.le_succ d)
    Derivation (frobeniusLevel F p d) (frobeniusLevel F p (d + 1)) (frobeniusLevel F p (d + 1)) := by
  let := frobeniusLevelAlgebra F p (Nat.le_succ d)
  let e := frobeniusLevelEquiv F p (d + 1)
  have hc (t : frobeniusLevel F p d) : δ (e (algebraMap _ _ t)) = 0 := by
    rw [frobeniusLevelEquiv_algebraMap, δ.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  exact
    { toFun := fun x => e.symm (δ (e x))
      map_add' := fun x y => by simp
      map_smul' := fun t x => by
        apply e.injective
        simp [Algebra.smul_def, δ.leibniz, hc, smul_eq_mul]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by simp [δ.leibniz, smul_eq_mul] }

theorem frobeniusTwist_pow (δ : Derivation k F F) (d : ℕ) (x : frobeniusLevel F p (d + 1)) :
    ((frobeniusTwist F p δ d x : frobeniusLevel F p (d + 1)) : Ω) ^ p ^ (d + 1) =
      (δ (frobeniusLevelEquiv F p (d + 1) x) : Ω) :=
  congrArg Subtype.val ((frobeniusLevelEquiv F p (d + 1)).apply_symm_apply _)

/-- An ordinary Euler coordinate yields a normalized coordinate at the upper
level, as required by the Laurent-monomial filter. -/
theorem frobeniusTwist_eq_self (δ : Derivation k F F) (d : ℕ) (x : frobeniusLevel F p (d + 1))
    (hx : δ (frobeniusLevelEquiv F p (d + 1) x) = frobeniusLevelEquiv F p (d + 1) x) :
    frobeniusTwist F p δ d x = x := by
  change (frobeniusLevelEquiv F p (d + 1)).symm (δ (frobeniusLevelEquiv F p (d + 1) x)) = x
  rw [hx, RingEquiv.symm_apply_apply]

/-- Scale the loss bound through Frobenius. A bound C^p^(d + 1) on F gives
the bound C on level d + 1, for an actual extension of the valuation. -/
theorem valuation_frobeniusTwist_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (δ : Derivation k F F) (d : ℕ) (C : Γ)
    (hδ : ∀ y : F, v (δ y : Ω) ≤ C ^ p ^ (d + 1) * v (y : Ω)) (x : frobeniusLevel F p (d + 1)) :
    v ((frobeniusTwist F p δ d x : frobeniusLevel F p (d + 1)) : Ω) ≤ C * v (x : Ω) := by
  apply le_of_pow_le_pow_left₀ (expChar_pow_pos Ω p (d + 1)).ne' zero_le
  rw [← map_pow, frobeniusTwist_pow, mul_pow, ← map_pow]
  exact hδ (frobeniusLevelEquiv F p (d + 1) x)

end Derivation

end HereditaryAtomicity.AffinePerfection
