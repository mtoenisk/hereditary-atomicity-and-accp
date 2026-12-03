import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineMap
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra

/-! # Specializing the three slope coefficients of the cubic parameter open -/

noncomputable section

set_option maxHeartbeats 70000
set_option synthInstance.maxHeartbeats 5000

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameterPushout

open Polynomial
open scoped Polynomial TensorProduct

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable (k : Type*) [Field k]

abbrev Slopes := MvPolynomial (Fin 3) k
abbrev Coeff := MvPolynomial (Fin 4) k

/-- The slope variables are the three successors among the four cubic coefficients. -/
abbrev slopeAlgebra : Algebra (Slopes k) (Coeff k) :=
  ((MvPolynomial.finSuccEquiv k 3).symm.toRingHom.comp C).toAlgebra

attribute [local instance] slopeAlgebra

/-- Restriction of the structural map to the three slope coefficients. -/
abbrev slopeAwayAlgebra (g : Coeff k) : Algebra (Slopes k) (Localization.Away g) :=
  ((algebraMap (Coeff k) (Localization.Away g)).comp (algebraMap (Slopes k) (Coeff k))).toAlgebra

attribute [local instance] slopeAwayAlgebra

theorem slopeAwayTower (g : Coeff k) : IsScalarTower (Slopes k) (Coeff k) (Localization.Away g) :=
  IsScalarTower.of_algebraMap_eq' (R := Slopes k) (S := Coeff k) (A := Localization.Away g) rfl

attribute [local instance] slopeAwayTower

theorem slopeAlgebra_X (j : Fin 3) :
    algebraMap (Slopes k) (Coeff k) (MvPolynomial.X j) = MvPolynomial.X j.succ := by
  apply (MvPolynomial.finSuccEquiv k 3).injective
  change (MvPolynomial.finSuccEquiv k 3) ((MvPolynomial.finSuccEquiv k 3).symm _) = _
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]

/-- In the principal open, the three slope generators map to the successive cubic coefficients. -/
theorem slopeAwayAlgebra_X (g : Coeff k) (j : Fin 3) :
    algebraMap (Slopes k) (Localization.Away g) (MvPolynomial.X j) =
      algebraMap (Coeff k) (Localization.Away g) (MvPolynomial.X j.succ) :=
  congrArg (algebraMap (Coeff k) (Localization.Away g)) (slopeAlgebra_X k j)

private def reassociate : Coeff k ≃ₐ[Slopes k] (Slopes k)[X] :=
  AlgEquiv.ofRingEquiv (f := (MvPolynomial.finSuccEquiv k 3).toRingEquiv) fun r => by
    change (MvPolynomial.finSuccEquiv k 3) ((MvPolynomial.finSuccEquiv k 3).symm (C r)) = C r
    exact AlgEquiv.apply_symm_apply _ _

variable {k} {L : Type*} [Field L] [Algebra k L]

/-- Give the constants the slope algebra structure determined by evaluation at the chosen triple. -/
abbrev slopeEvaluation (b : Fin 3 → L) : Algebra (Slopes k) L :=
  (MvPolynomial.aeval (R := k) b).toRingHom.toAlgebra

private def polynomialEquiv (b : Fin 3 → L) :
    letI := slopeEvaluation (k := k) b
    L ⊗[Slopes k] Coeff k ≃ₐ[L] L[X] := by
  let := slopeEvaluation (k := k) b
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (reassociate k)).trans
    (polyEquivTensor' (Slopes k) L).symm

private theorem polynomialEquiv_tmul (b : Fin 3 → L) (p : Coeff k) :
    letI := slopeEvaluation (k := k) b
    polynomialEquiv b (1 ⊗ₜ[Slopes k] p) = MixedCommonLineCritical.verticalMap b p := by
  let := slopeEvaluation (k := k) b
  have ht : Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (reassociate k)
      ((1 : L) ⊗ₜ[Slopes k] p) = 1 ⊗ₜ[Slopes k] (reassociate k p) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  exact (congrArg (polyEquivTensor (Slopes k) L).symm ht).trans
    ((polyEquivTensor_symm_apply_tmul_eq_smul (Slopes k) L 1 (reassociate k p)).trans (one_smul L _))

private def awayPolynomialEquiv (b : Fin 3 → L) (g : Coeff k) :
    letI := slopeEvaluation (k := k) b
    Localization.Away ((1 : L) ⊗ₜ[Slopes k] g) ≃ₐ[L]
      Localization.Away (MixedCommonLineCritical.verticalMap b g) := by
  let := slopeEvaluation (k := k) b
  apply IsLocalization.algEquivOfAlgEquiv _ _ (polynomialEquiv b)
    (M := Submonoid.powers ((1 : L) ⊗ₜ[Slopes k] g))
    (T := Submonoid.powers (MixedCommonLineCritical.verticalMap b g))
  rw [Submonoid.map_powers, polynomialEquiv_tmul]

/-- The fibre of a principal open under specialization of the three slopes is the
principal open in the remaining polynomial variable. -/
def baseEquiv (b : Fin 3 → L) (g : Coeff k) :
    letI := slopeEvaluation (k := k) b
    L ⊗[Slopes k] Localization.Away g ≃ₐ[L] Localization.Away (MixedCommonLineCritical.verticalMap b g) := by
  let := slopeEvaluation (k := k) b
  exact (IsLocalization.Away.tensorProductEquivTMulRight (Slopes k) L g (Localization.Away g)).trans
    (awayPolynomialEquiv b g)

/-- The pushout sends a parameter polynomial to its vertical substitution. -/
theorem baseEquiv_tmul_one (b : Fin 3 → L) (g p : Coeff k) :
    letI := slopeEvaluation (k := k) b
    baseEquiv b g (1 ⊗ₜ[Slopes k] algebraMap (Coeff k) (Localization.Away g) p) =
      algebraMap L[X] (Localization.Away (MixedCommonLineCritical.verticalMap b g))
        (MixedCommonLineCritical.verticalMap b p) := by
  let := slopeEvaluation (k := k) b
  rw [baseEquiv, AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    awayPolynomialEquiv, IsLocalization.algEquivOfAlgEquiv_eq, polynomialEquiv_tmul]

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameterPushout
