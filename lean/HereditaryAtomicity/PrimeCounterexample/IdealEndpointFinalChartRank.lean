import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLiteralChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGenericRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion

/-! # Rank of the actual selected chart after final constant growth

The final field may be an infinite union. The generated component retains
the same divided generators. Its primitive degree over the algebraic closure
restricts to independent powers over the final affine coefficient ring.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage Polynomial
open scoped Polynomial nonZeroDivisors

/-- The natural inclusion of the old and new affine rings after extending
both to the same field. -/
@[instance_reducible] def finalChartAlgebra {U : Type*} [Field U] (T : Type*) [Field T]
    [Algebra T U] {A B : Subring U} (i : A ≤ B) : Algebra (Stage T A) (Stage T B) :=
  (Subalgebra.inclusion (Algebra.adjoin_mono i) : Stage T A →ₐ[T] Stage T B).toRingHom.toAlgebra

set_option maxHeartbeats 1400000 in
/-- Finite projectivity and exact relative degree on the literal final-constant
charts, as well as on their fraction fields. -/
theorem selected_final_chart_rank {U : Type*} [Field U] (l T Ω : Type*) [Field l] [Field T] [Field Ω]
    [Algebra l T] [Algebra T Ω] [Algebra l U] [Algebra T U] [Algebra Ω U]
    [IsScalarTower l T U] [IsScalarTower T Ω U] (A B : Subring U) (i : A ≤ B) (J : Ideal A)
    (y : B) (hy : (y : U) ≠ 0) (hB : B = componentRing A (algebraMap l U) J (y : U))
    {H W : Stage l A} {F : (Stage l A)[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hp : (J.map (oldMap l A))^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval (y : U) = 0)
    (hdegree : LinearIndependent (Stage Ω A) (fun i : Fin (m+n) => (y : U)^i.val)) :
    letI := finalChartAlgebra T i
    letI : FaithfulSMul (Stage T A) (Stage T B) := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (fun _ _ h => Subtype.ext (congrArg (fun v : Stage T B => (v : U)) h))
    letI := FractionRing.liftAlgebra (Stage T A) (FractionRing (Stage T B))
    Module.Finite (Stage T A) (Stage T B) ∧ Module.Projective (Stage T A) (Stage T B) ∧
      Module.finrank (Stage T A) (Stage T B) = m+n ∧
      Module.finrank (FractionRing (Stage T A)) (FractionRing (Stage T B)) = m+n := by
  let D := Stage T A
  let C := Stage T B
  let := finalChartAlgebra T i
  let : FaithfulSMul D C := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => Subtype.ext (congrArg (fun v : C => (v : U)) h))
  let := FractionRing.liftAlgebra D (FractionRing C)
  let : IsScalarTower D C U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := intermediateAlgebra l T A
  let := intermediateAlgebra T Ω A
  have : IsScalarTower (Stage l A) D U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D (Stage Ω A) U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul D (Stage Ω A) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => Subtype.ext (congrArg (fun v : Stage Ω A => (v : U)) h))
  let f := algebraMap (Stage l A) D
  let JT := J.map (oldMap T A)
  let z := oldMap T B y
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : D => (v : U)) h)
  have hJ : (J.map (oldMap l A)).map f = JT := by
    rw [Ideal.map_map]
    rfl
  have hp' : JT^ℓ = Ideal.span {f H} := by
    have h := congrArg (Ideal.map f) hp
    rwa [Ideal.map_pow, hJ, Ideal.map_span, Set.image_singleton] at h
  have hF' := (Polynomial.natDegree_map_le (p := F) (f := f)).trans_lt hF
  have hH' := (map_ne_zero_iff f hf).mpr hH
  have he' : (eliminant (f H) (f W) (F.map f) m n q).aeval (y : U) = 0 := by
    have hmap : (eliminant H W F m n q).map f = eliminant (f H) (f W) (F.map f) m n q := by
      simp [eliminant]
    rw [← hmap]
    exact (Polynomial.aeval_map_algebraMap ..).trans he
  have hκ : Set.range (algebraMap l U) ⊆ Set.range (algebraMap T U) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨algebraMap l T v, (IsScalarTower.algebraMap_apply l T U v).symm⟩
  have hh : C.toSubring = componentRing A (algebraMap T U) J (z : U) :=
    (stage_toSubring_eq_coefficientRing T B).trans
      ((congrArg (fun V => coefficientRing V (algebraMap T U)) hB).trans
        (coefficientRing_componentRing A _ _ hκ J (y : U)))
  let e : C ≃ₐ[D] extension JT (y : U) := selectedLiteralChartEquiv T A C.toSubring J z hh
  have hℓ : ℓ ≠ 0 := fun h => hm.ne' (by simp [heq,h])
  have hunit : IsUnit (JT : FractionalIdeal D⁰ (FractionRing D)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id D) JT hℓ hH' hp'
  have hi := hdegree.restrict_scalars' D
  let : Module.Finite D (extension JT (y : U)) := finite_extension JT (y : U)
    (JT.fg_of_isUnit (IsFractionRing.injective D _) hunit) (f H) (f W) (F.map f) hm heq hF' hy hp' he'
  let : Module.Projective D (extension JT (y : U)) := projective_extension JT hunit hm heq hF' hy hp' he' hi
  let : Module.Finite D C := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hdeg : Module.finrank D C = m+n := e.toLinearEquiv.finrank_eq.trans (extension_finrank JT hm heq hF' hy hp' he' hi)
  refine ⟨inferInstance, Module.Projective.of_equiv' e.symm.toLinearEquiv, hdeg, ?_⟩
  rw [IsFractionRing.finrank_eq D (FractionRing D) C (FractionRing C)]
  exact hdeg

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
