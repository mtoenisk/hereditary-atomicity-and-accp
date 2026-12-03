import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLiteralPushout
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedGeometry

/-! # A geometric certificate for the actual selected ordinary component

The old stage, intermediate coefficients and all geometric constants are
embedded in the same field. The generated-subring identity and the evolving
ideal equation identify the arithmetic component. One geometric Newton degree
and the geometric smooth chart then certify all its arithmetic invariants.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage Polynomial
open scoped TensorProduct Polynomial

set_option maxHeartbeats 1600000 in
theorem selectedOrdinary_of_geometric {U : Type*} [Field U] (k l Ω : Type*)
    [Field k] [Field l] [Field Ω] [IsAlgClosed Ω]
    [Algebra k l] [Algebra k Ω] [Algebra l Ω] [Algebra k U] [Algebra l U] [Algebra Ω U]
    [IsScalarTower k l Ω] [IsScalarTower k l U] [IsScalarTower k Ω U] [IsScalarTower l Ω U]
    [Algebra.IsIntegral k l] [Algebra.IsIntegral k Ω] [Algebra.IsIntegral l Ω]
    (A B : Subring U) [Algebra k A] [IsScalarTower k A U] [IsDomain (Ω ⊗[k] A)]
    [Algebra l B] [IsScalarTower l B U] [Algebra (Stage l A) B]
    [IsScalarTower (Stage l A) B U] [IsScalarTower l (Stage l A) B]
    (I J : Ideal A) (K : Ideal B) (y : B) (i : A ≤ B) (hy : (y : U) ≠ 0)
    (hB : B = componentRing A (algebraMap l U) J (y : U))
    (hK : J.map (Subring.inclusion i) = Ideal.span {y} * K)
    {H W : Stage l A} {F : (Stage l A)[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hp : (J.map (oldMap l A))^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval (y : U) = 0)
    (hdegree : LinearIndependent (Stage Ω A) (fun i : Fin (m+n) => (y : U)^i.val))
    (v h : Stage Ω A) :
    letI := oldAlgebra Ω A
    RealizedGeometry (k := Ω) I (J.map (oldMap Ω A)) (y : U) v h ℓ (m+n) →
    ArithmeticGeometry (k := l) (Ω := Ω) (A := Stage l A) (I.map (Subring.inclusion i)) K (m+n) := by
  let := oldAlgebra Ω A
  change RealizedGeometry (k := Ω) I (J.map (oldMap Ω A)) (y : U) v h ℓ (m+n) → _
  intro geom
  let := oldAlgebra l A
  let := intermediateAlgebra l Ω A
  have := intermediateTower l Ω A
  have : IsScalarTower (Stage l A) (Stage Ω A) U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (Stage l A) (Stage Ω A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout l Ω (Stage l A) (Stage Ω A) := literalCoefficientPushout l Ω k A
  have : FaithfulSMul (Stage l A) (Stage Ω A) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ heq => Subtype.ext (congrArg (fun z : Stage Ω A => (z : U)) heq))
  have hi := hdegree.restrict_scalars' (Stage l A)
  let J' := J.map (oldMap l A)
  have hmapped : J'.map (algebraMap (Stage l A) (Stage Ω A)) = J.map (oldMap Ω A) := by
    dsimp only [J']
    rw [Ideal.map_map]
    rfl
  have full : RealizedGeometry (k := Ω) I (J'.map (algebraMap (Stage l A) (Stage Ω A)))
      (y : U) v h ℓ (m+n) := by
    rwa [hmapped]
  apply selectedArithmeticGeometry l Ω A B I J y hy hB i K hK
  dsimp only
  rw [Ideal.map_map]
  exact arithmeticGeometry (k := l) (Ω := Ω) (G := Stage Ω A) (AlgHom.id (Stage l A) U)
    I J' hm heq hy hp hH hF he hi hdegree full

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
