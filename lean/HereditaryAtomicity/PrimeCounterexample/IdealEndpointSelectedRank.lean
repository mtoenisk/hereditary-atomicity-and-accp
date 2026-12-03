import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedSeparable
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPolicyGeometry

/-! # Arithmetic separability of the selected geometric component -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedCommonImage IdealEndpointGluing
attribute [local instance] FractionRing.liftAlgebra

variable {p ℓ i s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u} {q Δ}
    (Y : Selected Z B q Δ)

theorem Selected.separable_of_geometry (hold : Z.base.geometricallyIntegral)
    {I : Ideal Z.base.A} {z : Z.base.A} (h : Y.certifiesGeometry I z) :
    letI := (Subring.inclusion Y.inc).toAlgebra
    letI : FaithfulSMul Z.base.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (Subring.inclusion_injective Y.inc)
    Algebra.IsSeparable (FractionRing Z.base.A) (FractionRing Y.A) := by
  apply Y.arithmetic_separable hold
  let alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
  let alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
  let : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul :=
    Y.nextBase.coefficientTower
  let := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
  let D := MixedCommonImage.Stage Y.K Z.base.A
  have geom : ArithmeticGeometry (k := Y.K) (Ω := ConstantClosure p) (A := D)
      (I.map (Subring.inclusion Y.inc)) Y.J' (B.weights.m+B.weights.n) := h.2.2
  exact geom.rank_eq

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
