import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineFibres
import HereditaryAtomicity.PrimeCounterexample.MixedTangentInertiaLine
import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

/-! # Label-isolated inertia permutations on one vertical line

The slope triple is fixed throughout. Each component has a transverse
double contact at a parameter value that may vary with the component.
Inertia at these distinct places acts in a single joint splitting field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial
open scoped Polynomial
attribute [local instance] MixedTangentInertia.scalarComm

variable {k L I : Type*} [Field k] [Field L] [Algebra k L]

/-- The full moving polynomial for a single rational graph. The variable of
the coefficient ring is the constant coefficient of the cubic. -/
def pencil (U : k[X]) (r : ℕ) (b : Fin 3 → L) : L[X][X] :=
  (commonFibre U r b 0).map C + C X * X ^ r

/-- Substituting the parameter recovers the cubic fibre equation. -/
theorem pencil_at (U : k[X]) (r : ℕ) (b : Fin 3 → L) (t : L) :
    (pencil U r b).map (evalRingHom t) = commonFibre U r b t := by
  have he : (evalRingHom t).comp C = RingHom.id L := RingHom.ext fun _ => eval_C
  simp only [pencil, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,he,Polynomial.map_id,
    Polynomial.map_C,coe_evalRingHom,eval_X,Polynomial.map_pow,Polynomial.map_X]
  unfold commonFibre MixedOrdinary.cubic
  simp only [map_zero,zero_add]
  ring

/-- At a root away from the denominator, evaluation is a unit times the
local parameter. -/
theorem pencil_transverse (U : k[X]) (r : ℕ) (b : Fin 3 → L) (t a : L) (ha : a ≠ 0)
    (hroot : (commonFibre U r b t).eval a = 0) :
    Associated ((pencil U r b).eval (C a)) (X-C t) := by
  have hs : commonFibre U r b t = commonFibre U r b 0 + C t*X^r := by
    unfold commonFibre MixedOrdinary.cubic
    simp only [map_zero, zero_add]
    ring
  have h : (commonFibre U r b 0).eval a + t*a^r = 0 := by
    simpa only [hs,eval_add,eval_mul,eval_C,eval_pow,eval_X] using hroot
  have h₀ : (commonFibre U r b 0).eval a = -(t*a^r) := by linear_combination h
  have he : (pencil U r b).eval (C a) = (X-C t)*C (a^r) := by
    simp only [pencil,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_map_apply,h₀,map_neg,map_mul,map_pow]
    ring
  rw [he]
  exact (associated_mul_unit_right _ _ (isUnit_C.mpr (pow_ne_zero r ha).isUnit)).symm

open Classical in
/-- Over any model of the common parameter field and its joint splitting
field, every label has an automorphism isolating a transposition on that
label. All labels here use the same polynomial family. -/
theorem isolated_swaps [IsAlgClosed L] [Fintype I] {F M : Type*} [Field F] [Algebra L[X] F]
    [IsFractionRing L[X] F] [Field M] [Algebra F M] [Algebra L[X] M] [IsScalarTower L[X] F M]
    (b : Fin 3 → L) (hb : AlgebraicIndependent k b) (U : I → k[X]) (r : I → ℕ)
    (hprim : ∀ i, 0 < r i → (U i).eval 0 ≠ 0)
    (hdist : Pairwise fun i j => U i*X^(r j) - U j*X^(r i) ≠ 0)
    (hm : ∀ i, (pencil (U i) (r i) b).Monic)
    (hsep : (∏ i, (pencil (U i) (r i) b).map (algebraMap L[X] F)).Separable)
    [IsSplittingField F M (∏ i, (pencil (U i) (r i) b).map (algebraMap L[X] F))]
    (i₀ : I) :
    let P i := (pencil (U i) (r i) b).map (algebraMap L[X] F)
    ∃ σ : M ≃ₐ[F] M, (MulAction.toPermHom (M ≃ₐ[F] M) ((P i₀).rootSet M) σ).IsSwap ∧
      ∀ j ≠ i₀, MulAction.toPermHom (M ≃ₐ[F] M) ((P j).rootSet M) σ = 1 := by
  classical
  let V i := pencil (U i) (r i) b
  let P i := (V i).map (algebraMap L[X] F)
  obtain ⟨t,a,ha,hd,hs,hother⟩ := exists_isolated_common_fibre b hb U r hprim hdist i₀
  have hroot := (rootMultiplicity_pos'.mp (show 0 < (commonFibre (U i₀) (r i₀) b t).rootMultiplicity a by omega)).2
  have he := pencil_transverse (U i₀) (r i₀) b t a ha hroot
  obtain ⟨σ,hswap,hfix⟩ := MixedTangentInertia.exists_isolated_transposition_at_parameter
    (F := F) (L := M) V hm hsep i₀ a t he (by simpa only [V,pencil_at] using hd)
    (by simpa only [V,pencil_at] using hs) (by simpa only [V,pencil_at] using hother)
  have hEq (j : I) : (P j).rootSet M = (V j).rootSet M := by simp only [P,rootSet_map]
  let e (j : I) : (V j).rootSet M ≃ (P j).rootSet M :=
    { toFun := fun x => ⟨x, by rw [hEq]; exact x.property⟩
      invFun := fun x => ⟨x, by rw [← hEq]; exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨σ, MixedSpecializationRoots.isSwap_of_intertwines (e i₀) _ _
    (fun _ => rfl) hswap, fun j hj => ?_⟩
  exact MixedSpecializationRoots.eq_one_of_intertwines (e j) _ _ (fun _ => rfl) (hfix j hj)

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
