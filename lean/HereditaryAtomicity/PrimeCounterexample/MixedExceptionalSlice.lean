import HereditaryAtomicity.PrimeCounterexample.MixedBadSliceBound

/-! # Exceptional slices of a fixed finite algebra over a punctured line -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedExceptionalSlice

open Polynomial MixedBadSliceBound MixedFiniteAlgebraPoints
open scoped TensorProduct

/-- The same number of generators bounds all specializations, including those
where the puncturing polynomial becomes identically zero. -/
theorem exists_uniform_bad_slice_bound (U T B : Type*) [CommRing U] [CommRing T] [CommRing B]
    [Algebra U T] [Algebra U B] [Algebra U[X] T] [IsScalarTower U U[X] T]
    [Algebra T B] [IsScalarTower U T B] (h : U[X]) [IsLocalization.Away h T] [Module.Finite T B] :
    ∃ n : ℕ, ∀ (L : Type*) [Field L] [Fintype L] [Algebra U L],
      Nat.card ((L ⊗[U] B) →ₐ[L] L) ≤ n * Fintype.card L := by
  classical
  obtain ⟨n,z,hz⟩ := Module.Finite.exists_fin (R := T) (M := B)
  refine ⟨n, ?_⟩
  intro L _ _ _
  have : Algebra.FinitePresentation U[X] T := IsLocalization.Away.finitePresentation h
  have : Algebra.FiniteType U T := Algebra.FiniteType.trans (S := U[X]) inferInstance inferInstance
  have : Algebra.FiniteType U B := Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  let : Finite (T →ₐ[U] L) := finite_algHom_of_finite_target U T L
  let : Fintype (T →ₐ[U] L) := Fintype.ofFinite _
  let res (u : B →ₐ[U] L) := u.comp (IsScalarTower.toAlgHom U T B)
  let x := algebraMap U[X] T X
  have hi : Function.Injective (fun f : T →ₐ[U] L => f x) := by
    intro f g he
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply Polynomial.ringHom_ext
    · intro a
      change f (algebraMap U[X] T (algebraMap U U[X] a)) = g (algebraMap U[X] T (algebraMap U U[X] a))
      rw [← IsScalarTower.algebraMap_apply U U[X] T, f.commutes, g.commutes]
    · exact he
  have hbase : Nat.card (T →ₐ[U] L) ≤ Fintype.card L := by
    simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hi
  have hf (f : T →ₐ[U] L) : Nat.card {u : B →ₐ[U] L // res u = f} ≤ n := by
    let := f.toRingHom.toAlgebra
    let lift (u : {j : B →ₐ[U] L // res j = f}) : B →ₐ[T] L :=
      ⟨u.val.toRingHom, fun t => DFunLike.congr_fun u.property t⟩
    have hinj : Function.Injective lift := fun u v e => Subtype.ext (AlgHom.ext fun b => DFunLike.congr_fun e b)
    have : Finite (B →ₐ[T] L) := finite_algHom_of_finite_target T B L
    exact (Nat.card_le_card_of_injective _ hinj).trans (by simpa using point_fibre_le z hz)
  have : Finite (B →ₐ[U] L) := finite_algHom_of_finite_target U B L
  rw [← Nat.card_congr (AlgHom.liftEquiv U L B L), ← Nat.card_congr (Equiv.sigmaFiberEquiv res), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : T →ₐ[U] L, n := Finset.sum_le_sum fun f _ => hf f
    _ = n * Nat.card (T →ₐ[U] L) := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left n hbase

end HereditaryAtomicity.PrimeCounterexample.MixedExceptionalSlice
