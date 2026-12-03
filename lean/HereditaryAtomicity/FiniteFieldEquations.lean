import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Bounded equations and prescribed degrees over finite fields

A uniform bound on monic equations bounds every finite intermediate extension
via a primitive element. This forces the whole algebraic extension to be finite.
A primitive element of a finite-field extension of prescribed degree supplies
an actual monic irreducible polynomial of that degree.
-/

noncomputable section
namespace HereditaryAtomicity

open Polynomial

/-- Uniform monic equations over a finite field force a finite extension, with
its dimension bounded by the same integer. -/
theorem finite_of_finiteField_bounded_monic_equations
    (k E : Type*) [Field k] [Finite k] [Field E] [Algebra k E]
    (d : ℕ)
    (h : ∀ x : E, ∃ f : k[X], f.Monic ∧ f.natDegree ≤ d ∧ aeval x f = 0) :
    Module.Finite k E ∧ Finite E ∧ Module.finrank k E ≤ d := by
  let : Algebra.IsIntegral k E := ⟨fun x => by
    obtain ⟨f, hf, _, hx⟩ := h x
    exact ⟨f, hf, hx⟩⟩
  have hmin : ∀ x : E, (minpoly k x).natDegree ≤ d := by
    intro x
    obtain ⟨f, hf, hdeg, hx⟩ := h x
    exact (natDegree_le_natDegree (minpoly.min k x hf hx)).trans hdeg
  have hfinite : FiniteDimensional k E := by
    by_contra hn
    obtain ⟨L, hL, hlarge⟩ :=
      IntermediateField.exists_lt_finrank_of_infinite_dimensional (F := k) (E := E) hn d
    let : FiniteDimensional k L := hL
    obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_bot k L
    have hbound := hmin (L.val x)
    rw [minpoly.algHom_eq L.val L.val.injective x,
      (Field.primitive_element_iff_minpoly_natDegree_eq k x).mp hx] at hbound
    exact (not_lt_of_ge hbound) hlarge
  let : FiniteDimensional k E := hfinite
  refine ⟨hfinite, Module.finite_of_finite k, ?_⟩
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_bot k E
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq k x).mp hx]
  exact hmin x

/-- Every positive degree occurs as the degree of a monic irreducible polynomial
 over any finite field, without a restriction on the characteristic. -/
theorem finiteField_exists_monic_irreducible_natDegree
    (k : Type*) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ f : k[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n := by
  obtain ⟨p, hp⟩ := CharP.exists k
  let : CharP k p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let E := FiniteField.Extension k p n
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_bot k E
  refine ⟨minpoly k x, minpoly.monic (IsIntegral.of_finite k x),
    minpoly.irreducible (IsIntegral.of_finite k x), ?_⟩
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq k x).mp hx).trans
    (FiniteField.finrank_extension k p n)

end HereditaryAtomicity
