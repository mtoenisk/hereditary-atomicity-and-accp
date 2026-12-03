import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

/-! # Extending an isolated transposition to a larger normal residue field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial MulAction
open scoped Polynomial

attribute [local instance] scalarComm

variable {A F M E I : Type*} [CommRing A] [Field F] [Field M] [Field E]
  [Algebra A F] [Algebra F M] [Algebra F E] [Algebra A M] [Algebra A E]
  [IsScalarTower A F M] [IsScalarTower A F E] [Algebra M E] [IsScalarTower F M E]
  [IsScalarTower A M E] [Normal F E]

open Classical in
/-- If the marked component has an isolated transposition in a joint splitting
field `M`, its lift to any normal overfield `E` still acts on every labelled
root set by the prescribed permutation. -/
theorem extend_isolated_transposition (P : I → A[X]) (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, ((P i).map (algebraMap A M)).Splits) (i : I) (τ : M ≃ₐ[F] M)
    (ht : (toPermHom (M ≃ₐ[F] M) ((P i).rootSet M) τ).IsSwap)
    (hrest : ∀ j ≠ i, toPermHom (M ≃ₐ[F] M) ((P j).rootSet M) τ = 1) :
    ∃ σ : E ≃ₐ[F] E, (toPermHom (E ≃ₐ[F] E) ((P i).rootSet E) σ).IsSwap ∧
      ∀ j ≠ i, toPermHom (E ≃ₐ[F] E) ((P j).rootSet E) σ = 1 := by
  let ι := IsScalarTower.toAlgHom A M E
  let e j := rootsEquiv (P j) (hm j) (hs j) ι ι.injective.injOn
  have he (j) (x : (P j).rootSet M) : e j (τ • x) = τ.liftNormal E • e j x :=
    Subtype.ext (τ.liftNormal_commutes E x.val).symm
  exact ⟨τ.liftNormal E, isSwap_of_intertwines (e i) _ _ (he i) ht,
    fun j hj => eq_one_of_intertwines (e j) _ _ (he j) (hrest j hj)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots
