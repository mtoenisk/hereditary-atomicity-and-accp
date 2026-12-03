import HereditaryAtomicity.PrimeCounterexample.MixedPrimeSwapLift
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Specialization at a prime with separable labelled fibres

The splitting field of the specialized family is realized inside the residue
field of a prime of the generic normalization.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial MulAction
open scoped Polynomial

attribute [local instance] scalarComm

universe u
variable {A K L : Type u} {I : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [IsFractionRing A K] [Fintype I]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
open Classical in
/-- A labelled transposition in the splitting field of a separable fibre
lifts to a labelled transposition of the generic joint splitting field. -/
theorem exists_generic_swap_of_prime (p : Ideal A) [p.IsPrime]
    (P : I → A[X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField K L (∏ j, (P j).map (algebraMap A K))]
    (hgen : (∏ j, (P j).map (algebraMap A K)).Separable)
    (hsp : ∀ j, ((P j).map (algebraMap A p.ResidueField)).Separable) (i : I)
    (hline : ∀ (M : Type u) [Field M] [Algebra p.ResidueField M] [Algebra A M]
      [IsScalarTower A p.ResidueField M]
      [IsSplittingField p.ResidueField M (∏ j, (P j).map (algebraMap A p.ResidueField))],
      ∃ τ : M ≃ₐ[p.ResidueField] M,
        (toPermHom (M ≃ₐ[p.ResidueField] M) ((P i).rootSet M) τ).IsSwap ∧
        ∀ j ≠ i, toPermHom (M ≃ₐ[p.ResidueField] M) ((P j).rootSet M) τ = 1) :
    ∃ σ : L ≃ₐ[K] L, (toPermHom (L ≃ₐ[K] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, toPermHom (L ≃ₐ[K] L) ((P j).rootSet L) σ = 1 := by
  let B := integralClosure A L
  let : FiniteDimensional K L := IsSplittingField.finiteDimensional L (∏ j, (P j).map (algebraMap A K))
  have : IsGalois K L := IsGalois.of_separable_splitting_field hgen
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  obtain ⟨⟨q, hq, hqp⟩⟩ := Ideal.nonempty_primesOver (S := B) p
  let := Localization.AtPrime.algebraOfLiesOver p q
  let k := p.ResidueField
  let l := q.ResidueField
  let _ := ((algebraMap (B ⧸ q) l).comp (algebraMap (A ⧸ p) (B ⧸ q))).toAlgebra
  have : IsScalarTower (A ⧸ p) (B ⧸ q) l := .of_algebraMap_eq' rfl
  have : IsScalarTower (A ⧸ p) k l := by
    refine .of_algebraMap_eq fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa [RingHom.algebraMap_toAlgebra] using IsScalarTower.algebraMap_apply A k l x
  have : Normal k l := MixedSpecializationNormalization.normal_residue A K L B p q k l
  let r : B →ₐ[A] l := (IsScalarTower.toAlgHom A (B ⧸ q) l).comp (Ideal.Quotient.mkₐ A q)
  let f := ∏ j, (P j).map (algebraMap A k)
  have hs : (f.map (algebraMap k l)).Splits := by
    dsimp only [f]
    rw [Polynomial.map_prod]
    apply Splits.prod
    intro j _
    have hint : ((P j).map (algebraMap A B)).Splits :=
      MixedTangentInertia.splits_in_joint_normalization (K := K) (L := L) P hm j
    have h := hint.map (r : B →+* l)
    rw [map_map, r.comp_algebraMap] at h
    simpa only [map_map, ← IsScalarTower.algebraMap_eq A k l] using h
  let M := IntermediateField.adjoin k (f.rootSet l)
  have : IsSplittingField k M f := IntermediateField.adjoin_rootSet_isSplittingField hs
  have hfac (j : I) : ((P j).map (algebraMap A M)).Splits := by
    have h := IsSplittingField.splits M f
    dsimp only [f] at h
    rw [Polynomial.map_prod] at h
    simp_rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq A k M] at h
    exact (splits_prod_iff (fun j _ => ((hm j).map _).ne_zero)).mp h j (Finset.mem_univ j)
  have : IsScalarTower A M l := IsScalarTower.to₁₃₄ A k M l
  obtain ⟨τ,ht,hrest⟩ := hline M
  obtain ⟨σ,hswap,hfix⟩ := extend_isolated_transposition (E := l) P hm hfac i τ ht hrest
  refine exists_generic_swap_of_residue (K := K) p q k l P hm hgen (fun j => ?_) i σ hswap hfix
  have hsep : ((P j).map (algebraMap A k)).Separable := hsp j
  simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq A k l] using
    hsep.map (f := algebraMap k l)

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots
