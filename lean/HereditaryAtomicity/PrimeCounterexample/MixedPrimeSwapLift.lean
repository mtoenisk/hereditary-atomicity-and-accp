import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationNormalization
import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationSwap
import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationNormalLift
import HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

/-! # Specialization of a joint splitting-field action at any prime

The prime stabilizer in the generic Galois group realizes a prescribed
residue automorphism. Monicity makes all generic roots integral, and
separability at the prime lifts its action on each labelled fibre.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial MulAction
open scoped Polynomial

attribute [local instance] scalarComm

variable {A K L I : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [IsFractionRing A K] [Fintype I]
variable (p : Ideal A) (q : Ideal (integralClosure A L)) [q.IsPrime] [q.LiesOver p]
variable (k l : Type*) [Field k] [Field l] [Algebra (A ⧸ p) k] [Algebra ((integralClosure A L) ⧸ q) l]
  [Algebra (A ⧸ p) l] [IsScalarTower (A ⧸ p) ((integralClosure A L) ⧸ q) l]
  [Algebra k l] [IsScalarTower (A ⧸ p) k l]
  [IsFractionRing (A ⧸ p) k] [IsFractionRing ((integralClosure A L) ⧸ q) l]
  [Algebra A k] [Algebra A l] [IsScalarTower A k l] [IsScalarTower A ((integralClosure A L) ⧸ q) l]

include p q in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
open Classical in
/-- A transposition on one labelled factor and the identity on all others in
the residue field lift together to the generic joint Galois group. -/
theorem exists_generic_swap_of_residue
    (P : I → A[X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField K L (∏ j, (P j).map (algebraMap A K))]
    (hgen : (∏ j, (P j).map (algebraMap A K)).Separable)
    (hsp : ∀ j, ((P j).map (algebraMap A l)).Separable)
    (i : I) (τ : l ≃ₐ[k] l) (ht : (toPermHom (l ≃ₐ[k] l) ((P i).rootSet l) τ).IsSwap)
    (hrest : ∀ j ≠ i, toPermHom (l ≃ₐ[k] l) ((P j).rootSet l) τ = 1) :
    ∃ σ : L ≃ₐ[K] L, (toPermHom (L ≃ₐ[K] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, toPermHom (L ≃ₐ[K] L) ((P j).rootSet L) σ = 1 := by
  let B := integralClosure A L
  let G := L ≃ₐ[K] L
  let : FiniteDimensional K L := IsSplittingField.finiteDimensional L (∏ j, (P j).map (algebraMap A K))
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : IsGalois K L := IsGalois.of_separable_splitting_field hgen
  let : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction A K L B
  have : SMulCommClass G A B := ⟨fun g a b => (galRestrict A K L B g).toLinearEquiv.map_smul a b⟩
  obtain ⟨σ, _, hσ⟩ := MixedSpecializationNormalization.exists_lift A K L B p q k l τ
  let r : B →ₐ[A] l := (IsScalarTower.toAlgHom A (B ⧸ q) l).comp (Ideal.Quotient.mkₐ A q)
  refine ⟨σ, lift_isolated_transposition P hm
    (MixedTangentInertia.splits_in_joint_normalization (K := K) (L := L) P hm)
    (IsScalarTower.toAlgHom A B L) Subtype.val_injective r hsp τ σ (fun b => (hσ b).symm)
    (fun b => algebraMap_galRestrict_apply A σ b) i ht hrest⟩

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots
