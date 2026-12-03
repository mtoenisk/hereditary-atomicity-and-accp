import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Scalar extension of an affine principal open in polynomial parameter space -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedParameterOpenBaseChange

open scoped TensorProduct

variable {J k l : Type*} [CommRing k] [CommRing l] [Algebra k l]

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

@[instance_reducible] private def tensorAlgebra (g' : MvPolynomial J l) :
    Algebra (l ⊗[k] MvPolynomial J k) (Localization.Away g') :=
  ((algebraMap (MvPolynomial J l) (Localization.Away g')).comp
    (MvPolynomial.algebraTensorAlgEquiv k l).toRingHom).toAlgebra

attribute [local instance] tensorAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem tensorTower (g' : MvPolynomial J l) :
    IsScalarTower l (l ⊗[k] MvPolynomial J k) (Localization.Away g') := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change _ = algebraMap (MvPolynomial J l) (Localization.Away g')
    (MvPolynomial.algebraTensorAlgEquiv k l (algebraMap l _ r))
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

attribute [local instance] tensorTower

private theorem localizes (g : MvPolynomial J k) (g' : MvPolynomial J l)
    (hg : MvPolynomial.map (algebraMap k l) g = g') :
    IsLocalization ((Submonoid.powers g).map (Algebra.TensorProduct.includeRight (R := k) (A := l)))
      (Localization.Away g') := by
  apply IsLocalization.of_ringEquiv_left (M₁ := Submonoid.powers g')
    (MvPolynomial.algebraTensorAlgEquiv k l).toRingEquiv _ (fun _ => rfl)
  simp [Submonoid.map_powers, hg]

/-- Extending coefficients in the principal open inverts the image of its defining polynomial. -/
def baseEquiv (g : MvPolynomial J k) (g' : MvPolynomial J l)
    [Algebra k (Localization.Away g)] [IsScalarTower k (MvPolynomial J k) (Localization.Away g)]
    (hg : MvPolynomial.map (algebraMap k l) g = g') :
    l ⊗[k] Localization.Away g ≃ₐ[l] Localization.Away g' := by
  let := localizes g g' hg
  exact IsLocalization.tensorProductEquivOfMapIncludeRight k l (Submonoid.powers g)
    (Localization.Away g) (Localization.Away g')

/-- The comparison maps polynomial inputs by the original coefficient extension. -/
theorem baseEquiv_tmul_one (g : MvPolynomial J k) (g' : MvPolynomial J l)
    [Algebra k (Localization.Away g)] [IsScalarTower k (MvPolynomial J k) (Localization.Away g)]
    (hg : MvPolynomial.map (algebraMap k l) g = g') (p : MvPolynomial J k) :
    baseEquiv g g' hg (1 ⊗ₜ[k] algebraMap _ (Localization.Away g) p) =
      algebraMap _ (Localization.Away g') (MvPolynomial.map (algebraMap k l) p) := by
  let := localizes g g' hg
  rw [baseEquiv, IsLocalization.tensorProductEquivOfMapIncludeRight_tmul]
  change algebraMap _ (Localization.Away g') (MvPolynomial.algebraTensorAlgEquiv k l (1 ⊗ₜ[k] p)) = _
  simp

end HereditaryAtomicity.PrimeCounterexample.MixedParameterOpenBaseChange
