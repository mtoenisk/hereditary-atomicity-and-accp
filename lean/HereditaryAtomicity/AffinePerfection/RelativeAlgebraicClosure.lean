import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LinearDisjoint
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Relative algebraic closure in a finitely generated field

In the degree-one curve reduction, the relative algebraic closure of `k(t)` in
the ambient function field must be finite over `k(t)`. The argument below works
over any base field, including when the algebraic elements are inseparable.
-/

open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors

namespace HereditaryAtomicity.AffinePerfection

/-- Monomials in an algebraically independent family remain linearly independent
after adjoining every algebraic constant in the ambient field. -/
private theorem adjoin_linearDisjoint_constants
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent F x) :
    (Algebra.adjoin F (Set.range x)).LinearDisjoint (algebraicClosure F E).toSubalgebra := by
  let C := algebraicClosure F E
  let P := Algebra.adjoin F (Set.range x)
  let monomials := (MvPolynomial.basisMonomials ι F).map hx.aevalEquiv.toLinearEquiv
  apply Subalgebra.LinearDisjoint.of_basis_left P C.toSubalgebra monomials
  have hC : AlgebraicIndependent C x := hx.algebraicClosure
  have h := (MvPolynomial.basisMonomials ι C).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hC)
  simpa [monomials, P, Function.comp_def, MvPolynomial.coe_basisMonomials,
    MvPolynomial.aeval_monomial, AlgebraicIndependent.aevalEquiv_apply_coe] using h

/-- The relative algebraic closure of the base in a finitely generated field
extension is finite-dimensional over the base. -/
theorem finiteDimensional_algebraicClosure
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Algebra.EssFiniteType F E] :
    FiniteDimensional F (algebraicClosure F E) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  let x : s → E := Subtype.val
  let T := IntermediateField.adjoin F (Set.range x)
  let P := Algebra.adjoin F (Set.range x)
  let C := algebraicClosure F E
  let b := Module.Free.chooseBasis F C
  have hx : IsTranscendenceBasis F x := hs
  have : Algebra.IsAlgebraic T E := hx.isAlgebraic_field
  have : Algebra.EssFiniteType T E := Algebra.EssFiniteType.of_comp F T E
  have : FiniteDimensional T E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- The constant basis stays independent over the rational function field T.
  have hP : LinearIndependent P (C.val ∘ b) :=
    (adjoin_linearDisjoint_constants hx.1).linearIndependent_right_of_flat b.linearIndependent
  have hT : LinearIndependent T (C.val ∘ b) := hP.localization T (nonZeroDivisors P)
  have := hT.finite
  exact Module.Finite.of_basis b

end HereditaryAtomicity.AffinePerfection
