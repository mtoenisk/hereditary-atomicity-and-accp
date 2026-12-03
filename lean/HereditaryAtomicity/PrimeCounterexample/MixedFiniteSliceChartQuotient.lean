import HereditaryAtomicity.PrimeCounterexample.MixedSliceFractionField
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The specialized generic slice as a quotient over the rational parameter

The polynomial parameter on the original localized ring maps to the same
parameter on the specialized function field. The universal property of
localization identifies the two induced maps, so the fraction map is onto.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart

open Polynomial
open scoped Polynomial RatFunc TensorProduct

variable {U T B k : Type*} [CommRing U] [CommRing T] [CommRing B] [Field k]
  [Algebra U T] [Algebra U B] [Algebra T B] [IsScalarTower U T B]
  [Algebra U[X] T] [Algebra U k]

private theorem parameter_unit (h : U[X]) (hn : h.map (algebraMap U k) ≠ 0) :
    IsUnit (((algebraMap k[X] k⟮X⟯).comp (mapRingHom (algebraMap U k))) h) := by
  apply isUnit_iff_ne_zero.mpr
  change algebraMap k[X] k⟮X⟯ (h.map (algebraMap U k)) ≠ 0
  rw [← map_zero (algebraMap k[X] k⟮X⟯)]
  exact (RatFunc.algebraMap_injective k).ne_iff.mpr hn

/-- Specializing the coefficient ring and inverting a nonzero polynomial in
the rational function field extends uniquely to the punctured base. -/
def parameterMap (T : Type*) [CommRing T] [Algebra U[X] T] (h : U[X])
    [IsLocalization.Away h T] (hn : h.map (algebraMap U k) ≠ 0) : T →+* k⟮X⟯ :=
  IsLocalization.Away.lift h (parameter_unit h hn)

omit [Algebra U T] in
theorem parameterMap_polynomial (h : U[X]) [IsLocalization.Away h T]
    (hn : h.map (algebraMap U k) ≠ 0) (a : U[X]) :
    parameterMap T h hn (algebraMap U[X] T a) =
      algebraMap k[X] k⟮X⟯ (a.map (algebraMap U k)) :=
  IsLocalization.Away.lift_eq (S := T) h (parameter_unit h hn) a

omit [Algebra U T] [IsScalarTower U T B] in
/-- The specialized generic algebra surjects onto the actual fraction field
of the affine slice. It suffices to check specialization on polynomials,
before the parameter polynomial is inverted. -/
theorem exists_slice_quotient (h : U[X]) [IsLocalization.Away h T] [Module.Finite T B]
    (hn : h.map (algebraMap U k) ≠ 0) [IsDomain (k ⊗[U] B)]
    (K : Type*) [Field K] [Algebra (k ⊗[U] B) K] [IsFractionRing (k ⊗[U] B) K]
    [Algebra k K] [IsScalarTower k (k ⊗[U] B) K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    (hc : ∀ a : U[X], algebraMap (k ⊗[U] B) K
      (1 ⊗ₜ[U] (algebraMap T B (algebraMap U[X] T a))) =
        algebraMap k[X] K (a.map (algebraMap U k))) :
    letI := (parameterMap T h hn).toAlgebra
    ∃ π : k⟮X⟯ ⊗[T] B →ₐ[k⟮X⟯] K, Function.Surjective π := by
  let _ := (parameterMap T h hn).toAlgebra
  let _ := ((algebraMap k⟮X⟯ K).comp (parameterMap T h hn)).toAlgebra
  have : IsScalarTower T k⟮X⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k⟮X⟯ K := IsScalarTower.to₁₃₄ k k[X] k⟮X⟯ K
  let incl := (algebraMap (k ⊗[U] B) K).comp
    ((Algebra.TensorProduct.includeRight (R := U) (A := k) (B := B)).toRingHom.comp (algebraMap T B))
  have eq : incl = algebraMap T K := by
    apply IsLocalization.ringHom_ext (.powers h)
    apply RingHom.ext
    intro a
    change algebraMap (k ⊗[U] B) K (1 ⊗ₜ[U] algebraMap T B (algebraMap U[X] T a)) =
      algebraMap k⟮X⟯ K (parameterMap T h hn (algebraMap U[X] T a))
    rw [parameterMap_polynomial, ← IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K, hc]
  obtain ⟨π, hp, -⟩ := MixedSliceFractionField.surjective_sliceFractionMap
    (U := U) (T := T) (B := B) (L := k) (Q := k⟮X⟯) (F := K) (RingHom.congr_fun eq)
  exact ⟨π,hp⟩

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart
