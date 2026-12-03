import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticImage
import HereditaryAtomicity.PrimeCounterexample.MixedGenericSizeBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of the balanced membership gap through a change of constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage MixedGeometricImage MixedPrincipalSize MixedDivisorDegree
open scoped TensorProduct
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem tmul_as_smul {k Ω D : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing D] [Algebra k D] (s : Ω) (a : D) :
    s ⊗ₜ[k] a = s • ((1 : Ω) ⊗ₜ[k] a) := by simp [TensorProduct.smul_tmul']

/-- Contracting a tensor along a linear functional taking one to one recovers
membership in the old affine algebra. The square need only commute on old functions. -/
theorem mem_range_of_constant_extension {k Ω A B G C : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [CommRing B] [CommRing G] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra Ω G] [Algebra Ω C]
    (i : A →ₐ[k] B) (j : G →ₐ[Ω] C) (eA : Ω ⊗[k] A ≃ₐ[Ω] G) (eB : Ω ⊗[k] B ≃ₐ[Ω] C)
    (commute : ∀ a, j (eA (1 ⊗ₜ[k] a)) = eB (1 ⊗ₜ[k] i a))
    (b : B) (hb : eB (1 ⊗ₜ[k] b) ∈ j.range) : b ∈ i.range := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : Ω) ≠ 0)
  let d : Ω ⊗[k] B →ₗ[k] B := (TensorProduct.lid k B).toLinearMap.comp (φ.rTensor B)
  have dt (s : Ω) (x : B) : d (s ⊗ₜ[k] x) = φ s • x := by simp [d]
  have keeps (v : Ω ⊗[k] A) : d (eB.symm (j (eA v))) ∈ i.range := by
    induction v using TensorProduct.inductionOn with
    | tmul s a =>
      have hh : j (eA (s ⊗ₜ[k] a)) = eB (s ⊗ₜ[k] i a) := by
        rw [tmul_as_smul (k := k) s a, tmul_as_smul (k := k) s (i a),map_smul,map_smul,map_smul,commute]
      rw [hh,AlgEquiv.symm_apply_apply,dt]
      exact ⟨φ s • a,map_smul i _ _⟩
    | add x y hx hy => simpa only [map_add] using i.range.add_mem hx hy
  obtain ⟨g,hg⟩ := hb
  change j g = eB (1 ⊗ₜ[k] b) at hg
  obtain ⟨v,hv⟩ := eA.surjective g
  have hh := keeps v
  rw [hv,hg,AlgEquiv.symm_apply_apply,dt,hφ,one_smul] at hh
  exact hh

section Stages
variable {U : Type*} [Field U] (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k Ω] [Algebra Ω U] [Algebra k U] [IsScalarTower k Ω U] [Algebra.IsIntegral k Ω]

omit [IsScalarTower k Ω U] [Algebra.IsIntegral k Ω] in
/-- The arithmetic constants witnessing the tensor-domain property may be
chosen separately for the two ends of a repair. -/
theorem finalStageTensorDomain (P : Subring U) (k₀ : Type*) [Field k₀] [Algebra k₀ k]
    [Algebra k₀ Ω] [Algebra k₀ U] [IsScalarTower k₀ k Ω] [IsScalarTower k₀ k U]
    [IsScalarTower k₀ Ω U] [Algebra k₀ P] [IsScalarTower k₀ P U]
    [Algebra.IsIntegral k₀ k] [Algebra.IsIntegral k₀ Ω] [IsDomain (Ω ⊗[k₀] P)] :
    IsDomain (Ω ⊗[k] Stage k P) := by
  let : IsDomain (k ⊗[k₀] P) := intermediate_domain k₀ k Ω P
  exact (afterFieldEquiv Ω k P k₀).injective.isDomain _

/-- The canonical absolute tensor presentation of the literal final stage. -/
def finalStageTensor (P : Subring U) [IsDomain (Ω ⊗[k] Stage k P)] :
    Ω ⊗[k] Stage k P ≃ₐ[Ω] Stage Ω P := by
  have hr : ((Stage k P).val.toRingHom.range : Set U) = (Stage k P : Set U) := Subtype.range_coe
  exact (geometricModel (l := Ω) (Stage k P).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ ((congrArg (Algebra.adjoin Ω) hr).trans (after_field Ω k P)))

@[simp] theorem finalStageTensor_old (P : Subring U) [IsDomain (Ω ⊗[k] Stage k P)]
    (b : Stage k P) : (finalStageTensor k Ω P (1 ⊗ₜ[k] b) : U) = b := by
  change geometricMap (l := Ω) (Stage k P).val (1 ⊗ₜ[k] b) = _
  simp [geometricMap]

set_option maxHeartbeats 1200000 in
theorem mem_final_stage_of_mem_absolute {P Q : Subring U} (h : P ≤ Q)
    [IsDomain (Ω ⊗[k] Stage k P)] [IsDomain (Ω ⊗[k] Stage k Q)]
    (b : Stage k Q) (hb : (b : U) ∈ Stage Ω P) : (b : U) ∈ Stage k P := by
  let i : Stage k P →ₐ[k] Stage k Q := Subalgebra.inclusion (Algebra.adjoin_mono h)
  let j : Stage Ω P →ₐ[Ω] Stage Ω Q := Subalgebra.inclusion (Algebra.adjoin_mono h)
  have comm (a : Stage k P) : j (finalStageTensor k Ω P (1 ⊗ₜ[k] a)) =
      finalStageTensor k Ω Q (1 ⊗ₜ[k] i a) := by
    apply Subtype.ext
    exact (finalStageTensor_old k Ω P a).trans (finalStageTensor_old k Ω Q (i a)).symm
  have absMem : finalStageTensor k Ω Q (1 ⊗ₜ[k] b) ∈ j.range :=
    ⟨⟨b,hb⟩,Subtype.ext (finalStageTensor_old k Ω Q b).symm⟩
  obtain ⟨a,ha⟩ := mem_range_of_constant_extension i j _ _ comm b absMem
  have eq : (a : U) = (b : U) := congrArg (fun t : Stage k Q => (t : U)) ha
  exact eq ▸ a.property

variable {ι : Type*} {P Q : Subring U}
    [IsDomain (Ω ⊗[k] Stage k P)] [IsDomain (Ω ⊗[k] Stage k Q)]
    [IsIntegrallyClosed (Stage k Q)] [IsIntegrallyClosed (Stage Ω Q)]
    [Algebra (Seed ι k) (Stage k Q)] [IsScalarTower k (Seed ι k) (Stage k Q)]
    [Module.Finite (Seed ι k) (Stage k Q)] [FaithfulSMul (Seed ι k) (Stage k Q)]
    [Algebra (Seed ι Ω) (Stage Ω Q)] [IsScalarTower Ω (Seed ι Ω) (Stage Ω Q)]
    [Module.Finite (Seed ι Ω) (Stage Ω Q)] [FaithfulSMul (Seed ι Ω) (Stage Ω Q)]

set_option maxHeartbeats 1200000 in
/-- The absolute unit-size gap applies to every element of scaled size
less than one in the actual final-constant model of the same repair. -/
theorem mem_final_stage_of_small_repair (h : P ≤ Q)
    (coords : ∀ x : ι, (algebraMap (Seed ι k) (Stage k Q) (MvPolynomial.X x) : U) =
      (algebraMap (Seed ι Ω) (Stage Ω Q) (MvPolynomial.X x) : U))
    (gap : ∀ z : Stage Ω Q, size (ι := ι) (k := Ω) (Stage Ω Q) z ≤ 1 → (z : U) ∈ Stage Ω P)
    (τ : ℝ) (hτ : 1 ≤ τ) (b : Stage k Q) (small : τ * size (ι := ι) (k := k) (Stage k Q) b < 1) :
    (b : U) ∈ Stage k P := by
  let i := intermediateMap k Ω Q
  let e := (Algebra.IsPushout.cancelBaseChangeAlg k Ω (Seed ι k) (Seed ι Ω) (Stage k Q)).trans
    (finalStageTensor k Ω Q)
  have hold (a : Stage k Q) : e (1 ⊗ₜ[Seed ι k] a) = i a := by
    apply Subtype.ext
    change (e (1 ⊗ₜ[Seed ι k] a) : U) = (a : U)
    simpa only [e,AlgEquiv.trans_apply,Algebra.IsPushout.cancelBaseChangeAlg_tmul]
      using finalStageTensor_old k Ω Q a
  let E := MixedSizeBaseChange.over_polynomial_seed e i.toRingHom hold fun x => Subtype.ext (coords x)
  have oldSize : size (ι := ι) (k := Ω) (Stage Ω Q) (i b) =
      size (ι := ι) (k := k) (Stage k Q) b := by
    have he : E (1 ⊗ₜ[Seed ι k] b) = i b := hold b
    rw [← he]
    exact MixedSizeBaseChange.size_tensor_generic E b
  apply mem_final_stage_of_mem_absolute k Ω h b
  apply gap (i b)
  rw [oldSize]
  by_contra! large
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ) (zero_le_one.trans large.le)]

end Stages
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
