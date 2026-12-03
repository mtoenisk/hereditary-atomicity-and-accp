import HereditaryAtomicity.PrimeCounterexample.MixedPrimeSpecialization
import HereditaryAtomicity.PrimeCounterexample.MixedTangentInertiaLine

/-! # Specialization by a surjective coefficient map

The residue field at the kernel of a coefficient specialization is a
fraction field of its image. Thus all line factors and their root actions
can be read in the splitting field used for specialization at the kernel.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial
open scoped Polynomial
attribute [local instance] RingHom.ker_isPrime MixedTangentInertia.scalarComm

universe u

variable {A D : Type u} [CommRing A] [CommRing D] [IsDomain D] {I : Type*} [Fintype I]

open Classical in
/-- A surjection transports separability and the isolated transposition in a
joint splitting field to the residue field of its kernel. -/
theorem kernel_specialization (ψ : A →+* D) (hψ : Function.Surjective ψ) (P : I → A[X]) (i : I)
    (hsep : ∀ (F : Type u) [Field F] [Algebra D F] [IsFractionRing D F],
      (∏ j, ((P j).map ψ).map (algebraMap D F)).Separable)
    (hline : ∀ (F M : Type u) [Field F] [Field M] [Algebra D F] [IsFractionRing D F]
      [Algebra F M] [Algebra D M] [IsScalarTower D F M]
      [IsSplittingField F M (∏ j, ((P j).map ψ).map (algebraMap D F))],
      ∃ τ : M ≃ₐ[F] M, (MulAction.toPermHom (M ≃ₐ[F] M) (((P i).map ψ).rootSet M) τ).IsSwap ∧
        ∀ j ≠ i, MulAction.toPermHom (M ≃ₐ[F] M) (((P j).map ψ).rootSet M) τ = 1) :
    let k := (RingHom.ker ψ).ResidueField
    (∀ j, ((P j).map (algebraMap A k)).Separable) ∧
    ∀ (M : Type u) [Field M] [Algebra k M] [Algebra A M] [IsScalarTower A k M]
      [IsSplittingField k M (∏ j, (P j).map (algebraMap A k))],
      ∃ τ : M ≃ₐ[k] M, (MulAction.toPermHom (M ≃ₐ[k] M) ((P i).rootSet M) τ).IsSwap ∧
        ∀ j ≠ i, MulAction.toPermHom (M ≃ₐ[k] M) ((P j).rootSet M) τ = 1 := by
  classical
  let p := RingHom.ker ψ
  let k := p.ResidueField
  let e : (A ⧸ p) ≃+* D := RingHom.quotientKerEquivOfSurjective hψ
  let : Algebra D k := ((algebraMap (A ⧸ p) k).comp e.symm.toRingHom).toAlgebra
  let : IsFractionRing D k := (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := k) e).mp inferInstance
  have hc (a : A) : algebraMap D k (ψ a) = algebraMap A k a := by
    exact congrArg (algebraMap (A ⧸ p) k)
      (RingHom.quotientKerEquivOfSurjective_symm_apply hψ a)
  have hcomp : (algebraMap D k).comp ψ = algebraMap A k := RingHom.ext hc
  have he (j : I) : ((P j).map ψ).map (algebraMap D k) = (P j).map (algebraMap A k) := by
    rw [map_map, hcomp]
  constructor
  · intro j
    rw [← he]
    exact (hsep k).of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  · intro M _ _ _ _ hsplit
    let : Algebra D M := ((algebraMap k M).comp (algebraMap D k)).toAlgebra
    let : IsScalarTower D k M := IsScalarTower.of_algebraMap_eq' rfl
    let : IsSplittingField k M (∏ j, ((P j).map ψ).map (algebraMap D k)) := by
      simpa only [he] using hsplit
    obtain ⟨τ, hτ, hid⟩ := hline k M
    let : Algebra A D := ψ.toAlgebra
    let : IsScalarTower A D M := IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap A M a = algebraMap k M (algebraMap D k (ψ a))
      rw [hc, ← IsScalarTower.algebraMap_apply]
    let eqv (j : I) : ((P j).map ψ).rootSet M ≃ (P j).rootSet M :=
      Set.equivOfEq (Polynomial.rootSet_map M D (P j))
    have comm (j : I) (x : ((P j).map ψ).rootSet M) : eqv j (τ • x) = τ • eqv j x :=
      Subtype.ext rfl
    exact ⟨τ, isSwap_of_intertwines (eqv i) _ _ (comm i) hτ,
      fun j hj => eq_one_of_intertwines (eqv j) _ _ (comm j) (hid j hj)⟩


variable {K L : Type u} [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
  [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsFractionRing A K]

open Classical in
/-- A labelled isolated swap after a surjective coefficient specialization
lifts to an isolated swap on the same label in the generic splitting field. -/
theorem exists_generic_swap_of_surjective (ψ : A →+* D) (hψ : Function.Surjective ψ)
    (P : I → A[X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField K L (∏ j, (P j).map (algebraMap A K))]
    (hgen : (∏ j, (P j).map (algebraMap A K)).Separable) (i : I)
    (hsep : ∀ (F : Type u) [Field F] [Algebra D F] [IsFractionRing D F],
      (∏ j, ((P j).map ψ).map (algebraMap D F)).Separable)
    (hline : ∀ (F M : Type u) [Field F] [Field M] [Algebra D F] [IsFractionRing D F]
      [Algebra F M] [Algebra D M] [IsScalarTower D F M]
      [IsSplittingField F M (∏ j, ((P j).map ψ).map (algebraMap D F))],
      ∃ τ : M ≃ₐ[F] M, (MulAction.toPermHom (M ≃ₐ[F] M) (((P i).map ψ).rootSet M) τ).IsSwap ∧
        ∀ j ≠ i, MulAction.toPermHom (M ≃ₐ[F] M) (((P j).map ψ).rootSet M) τ = 1) :
    ∃ σ : L ≃ₐ[K] L, (MulAction.toPermHom (L ≃ₐ[K] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom (L ≃ₐ[K] L) ((P j).rootSet L) σ = 1 := by
  obtain ⟨hs, ht⟩ := kernel_specialization ψ hψ P i hsep hline
  exact exists_generic_swap_of_prime (RingHom.ker ψ) P hm hgen hs i ht

open Classical in
/-- A transverse double root at the origin of a surjectively cut out
parameter line supplies the isolated swap in the generic splitting field. -/
theorem exists_generic_swap_of_transverse_line {k : Type u} [Field k] [IsAlgClosed k]
    (ψ : A →+* k[X]) (hψ : Function.Surjective ψ) (P : I → A[X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField K L (∏ j, (P j).map (algebraMap A K))]
    (hgen : (∏ j, (P j).map (algebraMap A K)).Separable)
    (hsep : ∀ (F : Type u) [Field F] [Algebra k[X] F] [IsFractionRing k[X] F],
      (∏ j, ((P j).map ψ).map (algebraMap k[X] F)).Separable)
    (i : I) (a : k) (ht : Associated (((P i).map ψ).eval (C a)) X)
    (hd : (((P i).map ψ).map (evalRingHom (0:k))).rootMultiplicity a = 2)
    (hsimple : ∀ x ≠ a, (((P i).map ψ).map (evalRingHom (0:k))).rootMultiplicity x ≤ 1)
    (hothers : ∀ j ≠ i, (((P j).map ψ).map (evalRingHom (0:k))).Separable) :
    ∃ σ : L ≃ₐ[K] L, (MulAction.toPermHom (L ≃ₐ[K] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom (L ≃ₐ[K] L) ((P j).rootSet L) σ = 1 := by
  apply exists_generic_swap_of_surjective ψ hψ P hm hgen i hsep
  intro F M _ _ _ _ _ _ _ _
  exact MixedTangentInertia.exists_isolated_transposition_on_line (fun j => (P j).map ψ)
    (fun j => (hm j).map ψ) (hsep F) i a ht hd hsimple hothers

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots
