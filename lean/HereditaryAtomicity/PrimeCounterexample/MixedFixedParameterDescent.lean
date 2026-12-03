import HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
import HereditaryAtomicity.PrimeCounterexample.MixedParameterOpenBaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Fixed coefficient rings of Frobenius-stable principal opens -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen

open MixedAffineDescent
open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

variable (u : MvPolynomial ι K) (g : MvPolynomial ι E)
  [Algebra K (Localization.Away g)] [IsScalarTower K E (Localization.Away g)]

private def incl (openEquiv : E ⊗[K] Localization.Away u ≃ₐ[E] Localization.Away g) :
    Localization.Away u →ₐ[K] Localization.Away g :=
  (openEquiv.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight

private theorem incl_fixed (openEquiv : E ⊗[K] Localization.Away u ≃ₐ[E] Localization.Away g)
    (hopen : ∀ i : ι,
      openEquiv ((1 : E) ⊗ₜ[K] algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) =
        algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i))
    (ρ : Action K E (Localization.Away g))
    (hX : ∀ σ i, ρ.act σ (algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i))
    (a : Localization.Away u) (σ : E ≃ₐ[K] E) :
    ρ.act σ (incl u g openEquiv a) = incl u g openEquiv a := by
  have eq : (ρ.act σ).toAlgHom.comp (incl u g openEquiv) = incl u g openEquiv := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers u)
    apply MvPolynomial.ringHom_ext
    · intro t
      exact (((ρ.act σ).toAlgHom.comp (incl u g openEquiv)).commutes t).trans
        ((incl u g openEquiv).commutes t).symm
    · intro i
      change ρ.act σ (incl u g openEquiv (algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i))) =
        incl u g openEquiv (algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i))
      change ρ.act σ (openEquiv ((1 : E) ⊗ₜ[K] _)) = openEquiv ((1 : E) ⊗ₜ[K] _)
      rw [hopen, hX]
  exact DFunLike.congr_fun eq a

variable [FiniteDimensional K E] [IsGalois K E]

/-- On the fixed algebra, localization and descent of the polynomial coefficients agree. -/
def equivFixedOfBaseChange (openEquiv : E ⊗[K] Localization.Away u ≃ₐ[E] Localization.Away g)
    (hopen : ∀ i : ι,
      openEquiv ((1 : E) ⊗ₜ[K] algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) =
        algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i))
    (ρ : Action K E (Localization.Away g))
    (hX : ∀ σ i, ρ.act σ (algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) : Localization.Away u ≃ₐ[K] fixed ρ := by
  let f := (incl u g openEquiv).codRestrict (fixed ρ) fun a σ =>
    incl_fixed u g openEquiv hopen ρ hX a σ
  apply AlgEquiv.ofBijective f
  change Function.Bijective f.toLinearMap
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective K E f.toLinearMap).mp
  let e := openEquiv
  let b := baseChangeEquiv ρ
  have ht : b.toLinearEquiv.toLinearMap.restrictScalars K ∘ₗ f.toLinearMap.lTensor E =
      e.toLinearEquiv.toLinearMap.restrictScalars K := by
    apply TensorProduct.ext'
    intro t a
    change comparison ρ (t ⊗ₜ[K] f a) = e (t ⊗ₜ[K] a)
    rw [comparison_tmul]
    change t • e ((1 : E) ⊗ₜ[K] a) = e (t ⊗ₜ[K] a)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcomp : Function.Bijective (b ∘ f.toLinearMap.lTensor E) := by
    change Function.Bijective (b.toLinearEquiv.toLinearMap.restrictScalars K ∘ₗ f.toLinearMap.lTensor E)
    rw [ht]
    exact e.bijective
  exact hcomp.of_comp_left b.injective

/-- The fixed parameter algebra carries each descended cubic coordinate to the
corresponding geometric coordinate. -/
theorem equivFixedOfBaseChange_X (openEquiv : E ⊗[K] Localization.Away u ≃ₐ[E] Localization.Away g)
    (hopen : ∀ i : ι,
      openEquiv ((1 : E) ⊗ₜ[K] algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) =
        algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i))
    (ρ : Action K E (Localization.Away g))
    (hX : ∀ σ i, ρ.act σ (algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) (i : ι) :
    (equivFixedOfBaseChange u g openEquiv hopen ρ hX
      (algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) :
        Localization.Away g) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i) :=
  hopen i

end HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen
