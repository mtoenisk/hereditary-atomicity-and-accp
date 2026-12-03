import HereditaryAtomicity.PrimeCounterexample.MixedSurjectiveSwapLift
import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Isolated transpositions over the four independent cubic coefficients -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap

open Polynomial MixedSpecialization MixedTangentLine
open scoped Polynomial
attribute [local instance] MixedTangentInertia.scalarComm

universe u

variable {k E L : Type u} {I J : Type*} [Field k] [Infinite k] [IsAlgClosed k]
  [Field E] [Field L] [Fintype I] [Fintype J]

variable [Algebra (MvPolynomial (Fin 4) k) E] [IsFractionRing (MvPolynomial (Fin 4) k) E] [Algebra E L] [Algebra (MvPolynomial (Fin 4) k) L] [IsScalarTower (MvPolynomial (Fin 4) k) E L]

open Classical in
/-- In the joint splitting field over the four independent coefficients, each
geometric label admits a transposition fixing every other label pointwise. -/
theorem universalTagged_isolated_transposition (e w : I → k) (h : I → J → k)
    (htags : Function.Injective h) (slot : J → ℕ) (hslot : Function.Injective slot)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n)
    [IsSplittingField E L (∏ j, (universalTagged (e j) (w j) (h j) slot m n).map (algebraMap (MvPolynomial (Fin 4) k) E))]
    (i : I) :
    let G := L ≃ₐ[E] L
    let F (j : I) := (universalTagged (e j) (w j) (h j) slot m n).map (algebraMap (MvPolynomial (Fin 4) k) E)
    ∃ σ : G, (MulAction.toPermHom G ((F i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom G ((F j).rootSet L) σ = 1 := by
  classical
  let P (j : I) := universalTagged (e j) (w j) (h j) slot m n
  have hmon (j) : (P j).Monic := (universalTagged_monicOfDegree _ _ _ _ hn fun b => (hs b).2).monic
  have hgen : (∏ j, (P j).map (algebraMap (MvPolynomial (Fin 4) k) E)).Separable :=
    universalJoint_separable _ (IsFractionRing.injective (MvPolynomial (Fin 4) k) E) e w h htags slot hslot hm hn hs
  obtain ⟨c,a,R,_,hlineMon,hlineSep,hassoc,hfac,hr,_⟩ :=
    exists_tagged_tangent_line e w h htags slot hslot hm hn hs i
  let ψ := coefficientMap c
  let T (j : I) := taggedLine (e j) (w j) (h j) slot m n c
  have hT (j) : (P j).map ψ = T j := universalTagged_coefficientMap ..
  have hTmon : (∏ j, T j).Monic := monic_prod_of_monic _ _ fun j _ => hlineMon j
  have hsep (F : Type u) [Field F] [Algebra k[X] F] [IsFractionRing k[X] F] :
      (∏ j, ((P j).map ψ).map (algebraMap k[X] F)).Separable := by
    simp only [hT, ← Polynomial.map_prod]
    apply separable_of_separable_specialization hTmon (algebraMap k[X] (RatFunc k)) _
      (IsFractionRing.injective k[X] F)
    simpa only [Polynomial.map_prod] using hlineSep
  have hmarked : (T i).map (evalRingHom 0) = (X-C a)^2 * R i := by simpa [T] using hfac i
  obtain ⟨hdouble,hsingle⟩ := MixedSimpleTangency.simple_tangent_multiplicities a (hr i).1 (hr i).2
  rw [← hmarked] at hdouble hsingle
  have hothers (j : I) (hj : j ≠ i) : ((T j).map (evalRingHom 0)).Separable := by
    have heq : (T j).map (evalRingHom 0) = R j := by simpa [T,hj] using hfac j
    rw [heq]
    exact (hr j).1
  obtain ⟨σ,hswap,hfix⟩ := MixedSpecializationRoots.exists_generic_swap_of_transverse_line
    (K := E) (L := L) ψ (coefficientMap_surjective c) P hmon hgen hsep i a
    (by simpa only [hT] using hassoc) (by simpa only [hT] using hdouble)
    (by simpa only [hT] using hsingle) (by simpa only [hT] using hothers)
  let ι (j : I) : (P j).rootSet L ≃ ((P j).map (algebraMap (MvPolynomial (Fin 4) k) E)).rootSet L :=
    Set.equivOfEq (Polynomial.rootSet_map L E (P j)).symm
  have comm (j : I) (x : (P j).rootSet L) : ι j (σ • x) = σ • ι j x := Subtype.ext rfl
  exact ⟨σ, MixedSpecializationRoots.isSwap_of_intertwines (ι i) _ _ (comm i) hswap,
    fun j hj => MixedSpecializationRoots.eq_one_of_intertwines (ι j) _ _ (comm j) (hfix j hj)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
