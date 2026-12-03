import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLiteralChart

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage
open scoped TensorProduct
variable {U : Type*} [Field U] (l : Type*) [Field l] [Algebra l U]

variable (Ω k : Type*) [Field Ω] [Field k] [Algebra k l] [Algebra l Ω] [Algebra k Ω]
  [Algebra k U] [Algebra Ω U] [IsScalarTower k l Ω] [IsScalarTower k l U] [IsScalarTower k Ω U]
  [IsScalarTower l Ω U] [Algebra.IsIntegral k l] [Algebra.IsIntegral k Ω] [Algebra.IsIntegral l Ω]

set_option maxHeartbeats 1400000 in
/-- The two literal coefficient algebras form the pushout over the selected
finite constant field whenever the old affine algebra is geometrically integral. -/
theorem literalCoefficientPushout (A : Subring U) [Algebra k A] [IsScalarTower k A U]
    [IsDomain (Ω ⊗[k] A)] :
    letI := intermediateAlgebra l Ω A
    letI := intermediateTower l Ω A
    Algebra.IsPushout l Ω (Stage l A) (Stage Ω A) := by
  let := intermediateAlgebra l Ω A
  let := intermediateTower l Ω A
  have : IsDomain (l ⊗[k] A) := intermediate_domain k l Ω A
  exact isPushout_after_field Ω l A k (fun _ => rfl)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
