import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rational fibres of a commutative Lang map

The norm of a Lang image telescopes. If the geometric Lang map is surjective,
the norm-one criterion determines the precise number of rational points in
each fibre, independently of the ambient group's finiteness.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Function Finset
open scoped Classical

variable {G : Type*} [CommGroup G]

/-- The multiplicative Lang homomorphism associated with an endomorphism. -/
def langHom (σ : G →* G) : G →* G := σ / MonoidHom.id G

@[simp] theorem langHom_apply (σ : G →* G) (x : G) : langHom σ x = σ x / x := rfl

/-- The product of an element and its first iterated conjugates. -/
def frobeniusProduct (σ : G →* G) (n : ℕ) (x : G) : G :=
  ∏ j ∈ range n, σ^[j] x

theorem frobeniusProduct_lang (σ : G →* G) (n : ℕ) (x : G) :
    frobeniusProduct σ n (langHom σ x) = σ^[n] x / x := by
  unfold frobeniusProduct
  simp only [langHom_apply, iterate_map_div, ← Function.iterate_succ_apply]
  exact prod_range_div (fun i => σ^[i] x) n

/-- For a prescribed translate of the iterated endomorphism, a geometric Lang
fibre has exactly as many fixed points as the kernel of the Lang map if its
norm equals the translation, and has no fixed points otherwise. -/
theorem natCard_translated_lang_fibre (σ : G →* G) (hs : Function.Surjective (langHom σ))
    (n : ℕ) (a b : G) :
    Nat.card {x : G // σ^[n] x = b * x ∧ langHom σ x = a} =
      if frobeniusProduct σ n a = b then Nat.card {x : G // σ x = x} else 0 := by
  classical
  obtain ⟨z, rfl⟩ := hs a
  rw [frobeniusProduct_lang, div_eq_iff_eq_mul]
  by_cases hz : σ^[n] z = b * z
  · rw [ite_eq_left hz]
    let e : {x : G // σ x = x} ≃ {x : G // σ^[n] x = b * x ∧ langHom σ x = langHom σ z} :=
      { toFun := fun x => ⟨x.val * z, by
          rw [iterate_map_mul, iterate_fixed x.property, hz, mul_left_comm],
          by rw [map_mul, langHom_apply σ x.val, x.property, div_self', one_mul]⟩
        invFun := fun x => ⟨x.val / z, by
          have h : langHom σ (x.val / z) = 1 := by rw [map_div, x.property.2, div_self']
          exact div_eq_one.mp h⟩
        left_inv := fun x => Subtype.ext (mul_div_cancel_right x.val z)
        right_inv := fun x => Subtype.ext (div_mul_cancel x.val z) }
    exact Nat.card_congr e.symm
  · rw [ite_eq_right hz]
    have hnone : IsEmpty {x : G // σ^[n] x = b * x ∧ langHom σ x = langHom σ z} :=
      ⟨fun x => hz (div_eq_iff_eq_mul.mp (by
        rw [← frobeniusProduct_lang, ← x.property.2, frobeniusProduct_lang, x.property.1,
          mul_div_cancel_right]))⟩
    exact Nat.card_of_isEmpty

/-- The untwisted rational fibre is nonempty precisely in the norm-one class. -/
theorem natCard_fixed_lang_fibre (σ : G →* G) (hs : Function.Surjective (langHom σ))
    (n : ℕ) (a : G) :
    Nat.card {x : G // σ^[n] x = x ∧ langHom σ x = a} =
      if frobeniusProduct σ n a = 1 then Nat.card {x : G // σ x = x} else 0 := by
  simpa only [one_mul] using natCard_translated_lang_fibre σ hs n a 1

end HereditaryAtomicity.PrimeCounterexample
