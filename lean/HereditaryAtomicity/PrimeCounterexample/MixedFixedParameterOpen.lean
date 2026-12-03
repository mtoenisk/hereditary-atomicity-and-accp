import HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterDescent
import HereditaryAtomicity.PrimeCounterexample.MixedParameterOpenBaseChange

/-! # Descent of a principal open in affine parameter space -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen

open MixedAffineDescent
open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]
  (u : MvPolynomial ι K) (g : MvPolynomial ι E) (hu : MvPolynomial.map (algebraMap K E) u = g)

private theorem baseEquiv_X (i : ι) :
    MixedParameterOpenBaseChange.baseEquiv u g hu
      ((1 : E) ⊗ₜ[K] algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i) := by
  simpa only [MvPolynomial.map_X] using
    MixedParameterOpenBaseChange.baseEquiv_tmul_one u g hu (MvPolynomial.X i)

variable [Algebra K (Localization.Away g)] [IsScalarTower K E (Localization.Away g)]
  [FiniteDimensional K E] [IsGalois K E] (ρ : Action K E (Localization.Away g))
  (hX : ∀ σ i, ρ.act σ (algebraMap (MvPolynomial ι E) _ (MvPolynomial.X i)) =
    algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i))

/-- The fixed parameter algebra is the principal open defined by the descended polynomial. -/
def equivFixed (hu : MvPolynomial.map (algebraMap K E) u = g)
    (ρ : Action K E (Localization.Away g))
    (hX : ∀ σ i, ρ.act σ (algebraMap (MvPolynomial ι E) _ (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) :
    Localization.Away u ≃ₐ[K] fixed ρ :=
  equivFixedOfBaseChange u g (MixedParameterOpenBaseChange.baseEquiv u g hu)
    (baseEquiv_X u g hu) ρ hX

theorem equivFixed_X (i : ι) :
    (equivFixed u g hu ρ hX
      (algebraMap (MvPolynomial ι K) (Localization.Away u) (MvPolynomial.X i)) :
        Localization.Away g) =
      algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i) :=
  baseEquiv_X u g hu i

end HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen
