import HereditaryAtomicity.PrimeCounterexample.IdealEndpointModelEquation
import HereditaryAtomicity.PrimeCounterexample.MixedRealizedBoundary

/-! # Affine rank and generic separability over intermediate constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedCommonImage IdealEndpointGluing Polynomial
open scoped Polynomial nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {p ℓ i s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u} {q Δ}
    (Y : Selected Z B q Δ)
variable (T : Type*) [Field T] [Algebra T (ConstantClosure p)] [Algebra T U]
    [IsScalarTower T (ConstantClosure p) U] [CharP T p] (c : Y.K →+* T)
    (hc : (algebraMap T U).comp c = (algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom)
local notation "D" => MixedCommonImage.Stage T Z.base.A
local notation "N" => MixedCommonImage.Stage T Y.A
local notation "G" => MixedCommonImage.Stage (ConstantClosure p) Z.base.A

include hc in
set_option maxHeartbeats 1000000 in
theorem Selected.intermediate_rank (hl : 0<ℓ)
    (hdeg : LinearIndependent G (fun j : Fin (B.weights.m+B.weights.n) => (Y.y:U)^j.val)) :
    letI := finalChartAlgebra T Y.inc
    letI : FaithfulSMul D N := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (fun _ _ eq => Subtype.ext (congrArg (fun z : N => (z:U)) eq))
    Module.Finite D N ∧ Module.Projective D N ∧ Algebra.IsSeparable (FractionRing D) (FractionRing N) := by
  let := finalChartAlgebra T Y.inc
  have : FaithfulSMul D N := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ eq => Subtype.ext (congrArg (fun z : N => (z:U)) eq))
  have : IsScalarTower D N U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := intermediateAlgebra T (ConstantClosure p) Z.base.A
  have : IsScalarTower D G U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul D G := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ eq => Subtype.ext (congrArg (fun z : G => (z:U)) eq))
  let J := Z.J.map (oldMap T Z.base.A)
  let H := oldMap T Z.base.A Z.base.endpoint
  let W := oldMap T Z.base.A B.P.w
  let F := Y.modelTail T c
  let y := (Y.y : U)
  have hm := Nat.zero_lt_of_lt B.weights.m_large
  have hde := hdeg.restrict_scalars' D
  have hp := Z.modelPower T
  have hH : H≠0 := fun eq => Z.base.nonzero (congrArg Subtype.val eq)
  have hI : IsUnit (J : FractionalIdeal D⁰ (FractionRing D)) := by
    simpa only [Ideal.map_id] using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id D) J hl.ne' hH hp
  have root : aeval y (eliminant H W F B.weights.m B.weights.n q)=0 :=
    (aeval_algHom_apply (IsScalarTower.toAlgHom D N U) (oldMap T Y.A Y.y) _).trans
      ((congrArg (algebraMap N U) (Y.modelRoot T c hc)).trans (map_zero _))
  have constants : Set.range ((algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom) ⊆
      Set.range (algebraMap T U) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨c j,RingHom.congr_fun hc j⟩
  let e := Y.modelChart T constants
  let C := extension J y
  let : Module.Finite D C := finite_extension J y (J.fg_of_isUnit (IsFractionRing.injective D _) hI)
    H W F hm Y.m_eq (Y.modelTail_degree T c) Y.y_ne hp root
  let : Module.Projective D C := projective_extension J hI hm Y.m_eq (Y.modelTail_degree T c) Y.y_ne hp root hde
  let : Module.Finite D N := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have rank := e.toLinearEquiv.finrank_eq.trans (extension_finrank J hm Y.m_eq
    (Y.modelTail_degree T c) Y.y_ne hp root hde)
  let : CharP D p := charP_of_injective_algebraMap (algebraMap T D).injective p
  let : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
  exact ⟨inferInstance,Module.Projective.of_equiv' e.symm.toLinearEquiv,
    (MixedOrdinarySuccessor.Data.fraction_separable_and_degree (Fact.out : p.Prime)
      (K := FractionRing D) (L := FractionRing N) rank B.weights.primeTotal B.weights.degreeChar.symm).2⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
