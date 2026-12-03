import HereditaryAtomicity.PrimeCounterexample.IdealEndpointComponentImage
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeneric
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticComponent

/-! # Selecting an embedded finite ordinary algebra with a marked ideal

A finite extension of the old constants is first realized inside the
common field. A root of the marked eliminant then gives an actual finite
subring containing the ratio and all divided generators of the old ideal.
Both ideal and element recurrences hold at the selected stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial TwoEndpointProjection
open scoped Polynomial TensorProduct nonZeroDivisors

/-- A root of the marked equation in the chosen overfield is nonzero
because its constant coefficient is nonzero. -/
theorem exists_marked_root {A U : Type*} [CommRing A] [IsDomain A] [Field U] [IsAlgClosed U]
    [Algebra A U] (hinj : Function.Injective (algebraMap A U)) (H W : A) (F : A[X])
    {m n q : ℕ} (hm : 0<m) (hF : F.natDegree<n) (hH : H ≠ 0) :
    ∃ y : U, y ≠ 0 ∧ aeval y (eliminant H W F m n q) = 0 := by
  let φ := algebraMap A U
  let P := eliminant (φ H) (φ W) (F.map φ) m n q
  have hF' := (natDegree_map_le (p := F) (f := φ)).trans_lt hF
  have hdeg : P.natDegree=m+n := degree_eliminant _ _ _ hF'
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root P (fun he => by
    have hz := natDegree_eq_zero_iff_degree_le_zero.mpr he.le
    omega)
  change P.eval y = 0 at hy
  have heq : aeval y (eliminant H W F m n q) = 0 := by
    change (eliminant H W F m n q).eval₂ φ y = 0
    rw [← eval_map]
    simpa only [P,eliminant,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,map_pow] using hy
  refine ⟨y,?_,heq⟩
  rintro rfl
  change (eliminant H W F m n q).eval₂ φ 0 = 0 at heq
  apply pow_ne_zero q ((map_ne_zero_iff φ hinj).mpr hH)
  simpa only [eliminant, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    zero_pow hm.ne', zero_pow (show m+n ≠ 0 by omega), zero_mul, zero_add, map_pow] using heq

variable {k Ω U : Type*} [Field k] [Field Ω] [Field U] [Algebra k Ω] [Algebra Ω U] [IsAlgClosed U]

set_option maxHeartbeats 900000 in
/-- The marked finite arithmetic component realizes all of the chosen
cubic coefficients in the fixed algebraically closed overfield. -/
theorem exists_tagged_marked_component (K : IntermediateField k Ω) [FiniteDimensional k K]
    (A : Subring U) (hold : ∀ v : k, algebraMap Ω U (algebraMap k Ω v) ∈ A)
    (J : Ideal A) (hfg : J.FG) (H W : A) (hH : (H : U) ≠ 0) {ℓ m n q : ℕ}
    (hp : J^ℓ=Ideal.span {H}) (hℓ : 0<ℓ) (hm : 0<m) (hmeq : m=ℓ*q) (hn : 6<n)
    (slots : Finset ℕ) (tags : ℕ → A) (hslot : ∀ j ∈ slots, j<n) (c₀ c₁ c₂ c₃ : K) :
    let G := oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map ((algebraMap Ω U).comp K.val.toRingHom))
    ∃ B : Subring U, ∃ inc : A ≤ B, (Subring.inclusion inc).Finite ∧
      (∀ v : K, algebraMap Ω U (v : Ω) ∈ B) ∧ ∃ H' y : B, ∃ J' : Ideal B,
      (H' : U) ≠ 0 ∧ (y : U) ≠ 0 ∧ (H' : U)*(y : U)^ℓ = H ∧
      (H' : U)^q+(y : U)^n+G.eval (y : U) = W ∧
      J.map (Subring.inclusion inc) = Ideal.span {y}*J' ∧ J'^ℓ=Ideal.span {H'} ∧
      IsUnit (J' : FractionalIdeal B⁰ (FractionRing B)) ∧
      B = componentRing A ((algebraMap Ω U).comp K.val.toRingHom) J (y : U) := by
  let i₀ := (algebraMap Ω U).comp (algebraMap k Ω)
  let i₁ := (algebraMap Ω U).comp K.val.toRingHom
  let : Algebra k U := i₀.toAlgebra
  let : Algebra A U := A.subtype.toAlgebra
  let : Algebra k A := (i₀.codRestrict A hold).toAlgebra
  let : IsScalarTower k A U := IsScalarTower.of_algebraMap_eq' rfl
  let mapK : K →ₐ[k] U := ⟨i₁,fun _ => rfl⟩
  let ψ : A ⊗[k] K →ₐ[A] U := Algebra.TensorProduct.lift (Algebra.ofId A U) mapK (fun _ _ => Commute.all _ _)
  let S := ψ.range
  have hψ (a : A) (v : K) : ψ (a ⊗ₜ[k] v) = (a : U)*i₁ v := rfl
  have hK (v : K) : i₁ v ∈ S := ⟨1 ⊗ₜ[k] v,(hψ 1 v).trans (one_mul _)⟩
  have heqS : S.toSubring = coefficientRing A i₁ := by
    apply le_antisymm
    · exact MixedGeometricImage.tensor_range_le_subring ψ.toRingHom _ (fun a v =>
        (hψ a v).symm ▸ (coefficientRing A i₁).mul_mem (old_le_coefficientRing A i₁ a.property)
          (Subring.subset_closure (Or.inr ⟨v,rfl⟩)))
    · apply Subring.closure_le.mpr
      rintro z (hz|⟨v,rfl⟩)
      · exact S.algebraMap_mem ⟨z,hz⟩
      · exact hK v
  let kS := i₁.codRestrict S.toSubring hK
  let : Algebra K S := kS.toAlgebra
  let i := algebraMap A S
  let Js := J.map i
  let T := oldTagged slots (fun j => i (tags j)) ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map kS)
  have hT : T.natDegree < n := by
    let c : Fin 4 → K := ![c₀,c₁,c₂,c₃]
    have h := MixedIncidence.taggedTail_natDegree_lt (fun j : slots => i (tags j))
      (fun j : slots => (j : ℕ)) c hn (fun j => hslot _ j.property)
    change (oldTagged slots (fun j => i (tags j)) ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map (algebraMap K S))).natDegree < n
    rw [← taggedTail_eq_oldTagged (k := K) slots (fun j => i (tags j)) c₀ c₁ c₂ c₃]
    exact h
  have hpS : Js^ℓ=Ideal.span {i H} := by rw [show Js = J.map i from rfl,←Ideal.map_pow,hp,Ideal.map_span,Set.image_singleton]
  have hsH : i H ≠ 0 := fun h => hH (congrArg Subtype.val h)
  obtain ⟨y,hy,he⟩ := exists_marked_root (U := U) (A := S) Subtype.val_injective (i H) (i W) T hm hT hsH
  let B := extension Js y
  have hB : Module.Finite S B := finite_extension Js y (hfg.map i) _ _ _ hm hmeq hT hy hpS he
  have hS : Module.Finite A S := Module.Finite.of_surjective ψ.rangeRestrict.toLinearMap ψ.rangeRestrict_surjective
  have inc : A ≤ B.toSubring := fun z hz => B.algebraMap_mem (i ⟨z,hz⟩)
  have hi : Subring.inclusion inc = (algebraMap S B).comp i := rfl
  obtain ⟨H',hH',hpow⟩ := nextIdeal_pow Js y hy hpS
  have hrec : (H' : U)*y^ℓ = H := (eq_div_iff (pow_ne_zero _ hy)).mp hH'
  have heU : aeval y (eliminant (H : U) (W : U) (T.map S.val.toRingHom) m n q) = 0 := by
    have hmap : (eliminant (i H) (i W) T m n q).map S.val.toRingHom =
        eliminant (H : U) (W : U) (T.map S.val.toRingHom) m n q := by
      change (eliminant (i H) (i W) T m n q).map S.val.toRingHom =
        eliminant (S.val.toRingHom (i H)) (S.val.toRingHom (i W)) (T.map S.val.toRingHom) m n q
      simp only [eliminant, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
        Polynomial.map_C,Polynomial.map_X,map_pow]
    have hiS : S.val.toRingHom = algebraMap S U := rfl
    rw [←hmap, hiS, aeval_map_algebraMap]
    exact he
  have hTmap : T.map S.val.toRingHom = oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map i₁) := by
    simp only [T,oldTagged,Polynomial.map_add,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_sum,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]
    rfl
  have hfinc : (Subring.inclusion inc).Finite := by
    let := (Subring.inclusion inc).toAlgebra
    have : IsScalarTower (↥A) (↥S) (↥B) := IsScalarTower.of_algebraMap_eq' hi
    have := hS
    have := hB
    exact Module.Finite.trans (↥S) (↥B)
  refine ⟨B.toSubring,inc,hfinc,
    fun v => B.algebraMap_mem (kS v),H',ratio Js y,nextIdeal Js y,?_,hy,hrec,?_,?_,hpow,
    nextIdeal_invertible Js y hy hℓ hpS hH, ?_⟩
  · exact left_ne_zero_of_mul (hrec.trans_ne hH)
  · have he' := IdealEndpointProjection.marked_equation hy hmeq hrec.symm heU
    change (H' : U)^q + y^n + (oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map i₁)).eval y = W
    simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id,hTmap] using he'
  · rw [hi,←Ideal.map_map]
    exact (ratio_mul_nextIdeal Js y hy).symm
  · exact extension_eq_componentRing A i₁ J y S.toSubring heqS (fun a ha => S.algebraMap_mem ⟨a,ha⟩)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
