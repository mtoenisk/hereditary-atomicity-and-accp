import HereditaryAtomicity.PrimeCounterexample.MixedFiniteAlgebraPoints
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.FiniteStability

/-! # Point counting by the three slope coordinates -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSlicePointFibers
open scoped TensorProduct
open MvPolynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
abbrev Slopes (k : Type*) [Field k] := MvPolynomial (Fin 3) k
variable (B : Type*) [CommRing B] [Algebra k B] [Algebra (Slopes k) B] [IsScalarTower k (Slopes k) B]

/-- The algebra of the actual affine fibre over a selected slope triple. -/
abbrev fiber (v : Fin 3 → L) :=
  letI : Algebra (Slopes k) L := (aeval v : Slopes k →ₐ[k] L).toRingHom.toAlgebra
  L ⊗[Slopes k] B

abbrev fiberPoints (v : Fin 3 → L) :=
  letI : Algebra (Slopes k) L := (aeval v : Slopes k →ₐ[k] L).toRingHom.toAlgebra
  (L ⊗[Slopes k] B) →ₐ[L] L

/-- A point of the total algebra is exactly a slope triple and one point of
its base-changed affine fibre. This remains valid for empty or singular fibres. -/
def pointsEquiv : (B →ₐ[k] L) ≃ (v : Fin 3 → L) × fiberPoints (k := k) B v := by
  let U := Slopes k
  let res (f : B →ₐ[k] L) : U →ₐ[k] L := f.comp (IsScalarTower.toAlgHom k U B)
  let slopes (f : B →ₐ[k] L) (i : Fin 3) := res f (X i)
  apply (Equiv.sigmaFiberEquiv slopes).symm.trans
  refine Equiv.sigmaCongrRight fun v => ?_
  letI : Algebra U L := (aeval v : U →ₐ[k] L).toRingHom.toAlgebra
  have tower : IsScalarTower k U L := IsScalarTower.of_algebraMap_eq fun a => (aeval v).commutes a |>.symm
  let ξ : {f : B →ₐ[k] L // slopes f = v} ≃ (B →ₐ[U] L) := {
    toFun := fun f => ⟨f.val.toRingHom, fun a => by
      have eq : res f.val = aeval v := MvPolynomial.algHom_ext fun i => (congrFun f.property i).trans (aeval_X v i).symm
      exact DFunLike.congr_fun eq a⟩
    invFun := fun f => ⟨f.restrictScalars k, funext fun i => (f.commutes (X i)).trans (aeval_X v i)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact ξ.trans (AlgHom.liftEquiv U L B L)

/-- Sum the actual base-changed point counts over all slope parameters. -/
theorem card_eq_sum [Fintype L] [Algebra.FiniteType (Slopes k) B] :
    Nat.card (B →ₐ[k] L) = ∑ v : Fin 3 → L, Nat.card (fiberPoints (k := k) B v) := by
  let fin (v : Fin 3 → L) : Finite (fiberPoints (k := k) B v) := by
    let : Algebra (Slopes k) L := (aeval v : Slopes k →ₐ[k] L).toRingHom.toAlgebra
    exact MixedFiniteAlgebraPoints.finite_algHom_of_finite_target L (L ⊗[Slopes k] B) L
  rw [Nat.card_congr (pointsEquiv (k := k) (L := L) B), Nat.card_sigma]

end HereditaryAtomicity.PrimeCounterexample.MixedSlicePointFibers
