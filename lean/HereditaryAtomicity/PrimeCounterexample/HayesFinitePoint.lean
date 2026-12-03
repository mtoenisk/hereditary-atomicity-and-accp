import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierStep
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fin.Tuple.Basic

/-! # A finite field of definition for a point of the Hayes affine curve -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial IntermediateField
open scoped Polynomial

/-- The additive equation has a solution for every prescribed right side.
The degree argument only requires that the exponent exceed one. -/
private theorem exists_artinSchreier_root {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (q : ℕ) (hq : 1 < q) (a : Ω) : ∃ z : Ω, z ^ q - z = a := by
  have hX : (X : Polynomial Ω).natDegree < q := by simpa using hq
  have hC : (C a).natDegree < q := by simpa using (Nat.zero_lt_one.trans hq)
  have hm : (artinSchreierPolynomial q a).IsMonicOfDegree q :=
    ((isMonicOfDegree_X_pow Ω q).sub hX).sub hC
  have hd : (artinSchreierPolynomial q a).degree ≠ 0 := by
    apply (Polynomial.natDegree_pos_iff_degree_pos.mp _).ne'
    rw [hm.natDegree_eq]
    exact Nat.zero_lt_one.trans hq
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨z, ?_⟩
  simpa only [IsRoot.def, artinSchreierPolynomial, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    using hz

/-- At the torus coordinate one the two scales are both one. One sequence
of length max(l,r) therefore solves both triangular systems. Its entries
lie in a single finite extension inside the chosen algebraic closure. -/
theorem exists_finite_artinSchreier_chain (k : Type*) [Field k] (q : ℕ) (hq : 1 < q) (n : ℕ) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)), FiniteDimensional k E ∧
      ∃ u : Fin (n+1) → E, u 0 = 1 ∧ ∀ i : Fin n, u i.succ ^ q - u i.succ = u i.castSucc := by
  classical
  let Ω := AlgebraicClosure k
  choose root hroot using exists_artinSchreier_root (Ω := Ω) q hq
  let seq : ℕ → Ω := Nat.rec 1 (fun _ a => root a)
  let E := IntermediateField.adjoin k (Set.range (fun i : Fin (n+1) => seq i))
  have hu (i : Fin (n+1)) : seq i ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_range_self i)
  let u (i : Fin (n+1)) : E := ⟨seq i, hu i⟩
  refine ⟨E, IntermediateField.finiteDimensional_adjoin (fun a _ => Algebra.IsIntegral.isIntegral a),
    u, Subtype.ext rfl, ?_⟩
  intro i
  apply Subtype.ext
  exact hroot (seq i)

end HereditaryAtomicity.PrimeCounterexample
