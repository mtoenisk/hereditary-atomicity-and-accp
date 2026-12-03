import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Recovering the coefficient of proportional arithmetic functions -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

open scoped TensorProduct

/-- If two old affine functions are proportional over a constant extension
with injective tensor map, their coefficient was already an old constant.
Project onto the old denominator with a linear functional taking value one. -/
theorem scalar_of_proportional {k Ω U : Type*} [Field k] [Field Ω] [Field U] [Algebra k Ω]
    [Algebra Ω U] [Algebra k U] [IsScalarTower k Ω U] [Algebra.IsIntegral k Ω]
    (A : Subring U) [Algebra k A] [IsScalarTower k A U] [IsDomain (Ω ⊗[k] A)]
    (c : Ω) (a b : A) (hb : b ≠ 0) (eq : (a : U) = algebraMap Ω U c * (b : U)) :
    c ∈ (algebraMap k Ω).range := by
  let E := MixedCommonImage.stageEquiv Ω k A
  have h : 1 ⊗ₜ[k] a = c ⊗ₜ[k] b := by
    apply E.injective
    have hc : c ⊗ₜ[k] b = c • ((1 : Ω) ⊗ₜ[k] b) := by simp [TensorProduct.smul_tmul']
    rw [hc,map_smul]
    apply Subtype.ext
    change (E (1 ⊗ₜ[k] a) : U) = c • (E (1 ⊗ₜ[k] b) : U)
    rw [Algebra.smul_def]
    simpa only [E,MixedCommonImage.stageEquiv_one_tmul] using eq
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hb
  have e := congrArg (fun t => TensorProduct.rid k Ω (f.lTensor Ω t)) h
  exact ⟨f a,by simpa only [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,hf,Algebra.smul_def,mul_one,map_one,one_mul] using e⟩

end HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
