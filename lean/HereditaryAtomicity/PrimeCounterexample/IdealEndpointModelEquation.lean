import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedModel
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedEquation
import HereditaryAtomicity.PrimeCounterexample.MixedIncidence

/-! # The protected polynomial and ideal recurrence in every literal model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedCommonImage MixedSpecialization MixedAdaptiveTower MixedOrdinary IdealEndpointGluing
open Polynomial TwoEndpointProjection
open scoped Polynomial

variable {p ℓ i s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u} {q Δ}
    (Y : Selected Z B q Δ) (T : Type*) [Field T] [Algebra T U] (c : Y.K →+* T)
local notation "D" => MixedCommonImage.Stage T Z.base.A
local notation "N" => MixedCommonImage.Stage T Y.A
local notation "oD" => oldMap T Z.base.A
local notation "oN" => oldMap T Y.A

/-- The actual coefficients and tags of the selected arithmetic component. -/
def Selected.modelTail : D[X] :=
  taggedTail (fun j : B.T.slots => oD (B.T.a j)) Subtype.val
    (c Y.coeff.1) (c Y.coeff.2.1) (c Y.coeff.2.2.1) (c Y.coeff.2.2.2)

theorem Selected.modelTail_degree : (Y.modelTail T c).natDegree < B.weights.n :=
  MixedIncidence.taggedTail_natDegree_lt _ _ (c ∘ coordinates Y.coeff) B.six (fun j => B.bound j j.property)

theorem Stage.modelPower (Z : Stage p S ℓ i) :
    (Z.J.map (oldMap T Z.base.A))^ℓ = Ideal.span {oldMap T Z.base.A Z.base.endpoint} := by
  rw [←Ideal.map_pow,Z.power,Ideal.map_span,Set.image_singleton]

theorem Selected.modelRecurrence :
    letI := finalChartAlgebra T Y.inc
    (Z.J.map oD).map (algebraMap D N) = Ideal.span {oN Y.y}*(Y.J'.map oN) := by
  let := finalChartAlgebra T Y.inc
  have m := congrArg (Ideal.map oN) Y.recurrence
  rw [Ideal.map_map,Ideal.map_mul,Ideal.map_span,Set.image_singleton] at m
  rw [Ideal.map_map]
  exact m

set_option maxHeartbeats 900000 in
theorem Selected.modelRoot (hc : (algebraMap T U).comp c =
    (algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom) :
    letI := finalChartAlgebra T Y.inc
    aeval (oN Y.y) (eliminant (oD Z.base.endpoint) (oD B.P.w) (Y.modelTail T c) B.weights.m B.weights.n q)=0 := by
  let := finalChartAlgebra T Y.inc
  have : IsScalarTower D N U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h := Y.ratio_root_over oD ((algebraMap T D).comp c) (fun _ => rfl) hc
  apply Subtype.ext
  apply Eq.trans (aeval_algHom_apply (IsScalarTower.toAlgHom D N U) _ _).symm
  rw [show IsScalarTower.toAlgHom D N U (oN Y.y) = (Y.y : U) by rfl]
  change aeval (Y.y : U) (eliminant (oD Z.base.endpoint) (oD B.P.w) (Y.modelTail T c) B.weights.m B.weights.n q) = (0:U)
  simp only [Selected.modelTail,taggedTail_eq_oldTagged B.T.slots (fun j => oD (B.T.a j))]
  simpa only [MixedOrdinary.cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_pow,RingHom.comp_apply] using h

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
