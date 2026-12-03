import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticImage

/-! # Separability on the raw arithmetic marked component -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedCommonImage
open scoped TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ i s : ℕ} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q : ℕ} {Δ : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected Z B q Δ)
local notation "Ω₀" => ConstantClosure p

set_option maxHeartbeats 700000 in
/-- The constant step is separable and the following geometric component has
prime rank distinct from the characteristic. Their composite is the actual
inclusion of consecutive arithmetic fraction fields before the repair. -/
theorem Selected.arithmetic_separable (hold : Z.base.geometricallyIntegral)
    (rank : letI alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
      letI alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
      letI : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul := Y.nextBase.coefficientTower
      letI := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
      Module.finrank (MixedCommonImage.Stage Y.K Z.base.A) Y.A = B.weights.m+B.weights.n) :
    letI := (Subring.inclusion Y.inc).toAlgebra
    letI : FaithfulSMul Z.base.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (Subring.inclusion_injective Y.inc)
    Algebra.IsSeparable (FractionRing Z.base.A) (FractionRing Y.A) := by
  let := (Subring.inclusion Y.inc).toAlgebra
  have : FaithfulSMul Z.base.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subring.inclusion_injective Y.inc)
  let := Z.base.ambientAlgebra
  let := Z.base.coefficientAlgebra
  have := Z.base.ambientTower
  have := Z.base.coefficientTower
  let alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
  let alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
  have : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul :=
    Y.nextBase.coefficientTower
  have : @IsScalarTower Y.K Ω₀ U (inferInstance : Algebra Y.K Ω₀).toSMul
      (inferInstance : Algebra Ω₀ U).toSMul alKU.toSMul := Y.nextBase.ambientTower
  have := IsScalarTower.of_algebraMap_eq (R := Z.base.k) (S := Y.K) (A := U) fun _ => rfl
  let : FiniteDimensional Z.base.k Y.K := Y.finiteK
  have : Algebra.IsIntegral Z.base.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : Algebra.IsIntegral Y.K Ω₀ := Algebra.IsIntegral.tower_top Z.base.k
  let D := MixedCommonImage.Stage Y.K Z.base.A
  let := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
  obtain ⟨_,faith,_⟩ := intermediateNextFacts Y.K Z.base.A Y.A Y.inc
  let := oldAlgebra Y.K Z.base.A
  have : FaithfulSMul Z.base.A D := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => Subtype.ext (congrArg (fun x : D => (x : U)) h))
  have := IsScalarTower.of_algebraMap_eq (R := Z.base.A) (S := D) (A := Y.A) fun _ => rfl
  have := oldTower Y.K Z.base.k Z.base.A
  let : IsDomain (Ω₀ ⊗[Z.base.k] Z.base.A) := hold
  have : IsDomain (Y.K ⊗[Z.base.k] Z.base.A) := intermediate_domain Z.base.k Y.K Ω₀ Z.base.A
  have := literalPushout Y.K Z.base.k Z.base.A
  have : Module.Finite Z.base.A Y.A := Y.finiteA
  have : Module.Finite D Y.A := .of_restrictScalars_finite Z.base.A _ _
  have : CharP D p := charP_of_injective_algebraMap (algebraMap Y.K D).injective p
  have : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
  have sep := MixedOrdinarySuccessor.Data.fraction_separable_and_degree (Fact.out : p.Prime)
    (A := D) (B := Y.A) (K := FractionRing D) (L := FractionRing Y.A)
    rank B.weights.primeTotal B.weights.degreeChar.symm
  exact adjacent_arithmetic_separable Z.base.k Y.K Z.base.A D Y.A sep.2

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
