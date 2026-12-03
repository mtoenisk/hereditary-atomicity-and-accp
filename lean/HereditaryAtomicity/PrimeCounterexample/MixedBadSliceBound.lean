import HereditaryAtomicity.PrimeCounterexample.MixedIntegralSpanning
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteAlgebraPoints
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Finite

/-! # A uniform bound on the exceptional vertical slices -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedBadSliceBound
open Polynomial MixedIntegralSpanning MixedFiniteAlgebraPoints
open scoped Polynomial TensorProduct

/-- Any residue fibre of a finite chart has at most as many rational points as
the size of a fixed module spanning family, including singular fibres. -/
theorem point_fibre_le {T B k ι : Type*} [CommRing T] [CommRing B] [Algebra T B]
    [Module.Finite T B] [Field k] [Algebra T k] [Fintype ι] (z : ι → B)
    (hz : Submodule.span T (Set.range z) = ⊤) : Nat.card (B →ₐ[T] k) ≤ Fintype.card ι := by
  rw [Nat.card_congr (AlgHom.liftEquiv T k B k)]
  exact (card_algHom_le_finrank k (k ⊗[T] B) k).trans
    (finrank_le_of_span_eq_top (span_baseChange (L := k) z hz))

/-- A punctured coordinate line has at most |k| rational points. -/
theorem punctured_base_card_le (k T : Type*) [Field k] [Fintype k] [CommRing T]
    [Algebra k T] [Algebra k[X] T] [IsScalarTower k k[X] T]
    (t : k[X]) [IsLocalization.Away t T] : Nat.card (T →ₐ[k] k) ≤ Fintype.card k := by
  let x := algebraMap k[X] T X
  have hi : Function.Injective (fun (f : T →ₐ[k] k) => f x) := by
    intro f g h
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply Polynomial.ringHom_ext
    · intro a
      change f (algebraMap k[X] T (C a)) = g (algebraMap k[X] T (C a))
      change f (algebraMap k[X] T (algebraMap k k[X] a)) = g (algebraMap k[X] T (algebraMap k k[X] a))
      rw [← IsScalarTower.algebraMap_apply k k[X] T, f.commutes, g.commutes]
    · exact h
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hi

/-- Every line of a fixed finite cover has at most rank·|k| points. -/
theorem bad_slice_card_le (k T B : Type*) [Field k] [Fintype k] [CommRing T] [CommRing B]
    [Algebra k T] [Algebra k[X] T] [IsScalarTower k k[X] T]
    [Algebra k B] [Algebra T B] [IsScalarTower k T B] [Module.Finite T B]
    (t : k[X]) [IsLocalization.Away t T] {n : ℕ} (z : Fin n → B)
    (hz : Submodule.span T (Set.range z) = ⊤) : Nat.card (B →ₐ[k] k) ≤ n * Fintype.card k := by
  classical
  have : Algebra.FinitePresentation k[X] T := IsLocalization.Away.finitePresentation t
  have : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  let : Finite (T →ₐ[k] k) := finite_algHom_of_finite_target k T k
  let : Finite (B →ₐ[k] k) := finite_algHom_of_finite_target k B k
  let : Fintype (T →ₐ[k] k) := Fintype.ofFinite _
  let res (u : B →ₐ[k] k) := u.comp (IsScalarTower.toAlgHom k T B)
  have hf (f : T →ₐ[k] k) : Nat.card {u : B →ₐ[k] k // res u = f} ≤ n := by
    let := f.toRingHom.toAlgebra
    let lift (u : {j : B →ₐ[k] k // res j = f}) : B →ₐ[T] k :=
      ⟨u.val.toRingHom, fun t => DFunLike.congr_fun u.property t⟩
    have hi : Function.Injective lift := fun u v h => Subtype.ext (AlgHom.ext fun b => DFunLike.congr_fun h b)
    have : Finite (B →ₐ[T] k) := finite_algHom_of_finite_target T B k
    exact (Nat.card_le_card_of_injective _ hi).trans (by simpa using point_fibre_le (k := k) z hz)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv res), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : T →ₐ[k] k, n := Finset.sum_le_sum fun f _ => hf f
    _ = n * Nat.card (T →ₐ[k] k) := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (punctured_base_card_le k T t)

end HereditaryAtomicity.PrimeCounterexample.MixedBadSliceBound
