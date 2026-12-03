import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedActive
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedEquation
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # Active lifts on an ordinary successor selected by the arithmetic construction -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Polynomial MixedAdaptiveTower MixedCommonImage MixedSpecialization
open IdealEndpointGluing TwoEndpointProjection
open scoped Polynomial Classical

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ i s : ℕ} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q : ℕ} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected Z B q H)

/-- Every point of the marked ideal lifts to the residual ideal with nonzero selected
ratio and also to a point where that ratio vanishes. The defining polynomial, the
degree bound and the ideal recurrence are those of the chosen arithmetic component. -/
theorem Selected.active_maps {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (hli : letI : Algebra Y.K U :=
        ((algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom).toAlgebra
      LinearIndependent (MixedCommonImage.Stage Y.K Z.base.A)
        (fun j : Fin (B.weights.m + B.weights.n) => (Y.y : U)^j.val))
    (φ : Z.base.A →+* Ω) (hφ : Z.J ≤ RingHom.ker φ) :
    (∃ f : Y.A →+* Ω, f.comp (Subring.inclusion Y.inc) = φ ∧ Y.J' ≤ RingHom.ker f ∧ f Y.y ≠ 0) ∧
      ∃ g : Y.A →+* Ω, g.comp (Subring.inclusion Y.inc) = φ ∧ g Y.y = 0 := by
  let alOldU : Algebra Z.base.k U :=
    ((algebraMap (ConstantClosure p) U).comp Z.base.k.val.toRingHom).toAlgebra
  let alKU : Algebra Y.K U := ((algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom).toAlgebra
  let alOld : Algebra Z.base.k Z.base.A := (oldConstant Z.base).toAlgebra
  have : @IsScalarTower Z.base.k Z.base.A U alOld.toSMul (inferInstance : Algebra Z.base.A U).toSMul alOldU.toSMul :=
    IsScalarTower.of_algebraMap_eq (R := Z.base.k) (S := Z.base.A) (A := U) fun _ => rfl
  have : @IsScalarTower Z.base.k Y.K U (inferInstance : Algebra Z.base.k Y.K).toSMul alKU.toSMul alOldU.toSMul :=
    IsScalarTower.of_algebraMap_eq (R := Z.base.k) (S := Y.K) (A := U) fun _ => rfl
  let : FiniteDimensional Z.base.k Y.K := Y.finiteK
  let D := MixedCommonImage.Stage Y.K Z.base.A
  let o := oldMap Y.K Z.base.A
  let a (j : ℕ) := o (B.T.a j)
  let z := Y.coeff
  refine selected_tagged_active_maps Z.base.k Y.K Z.base.A Y.A Z.J Y.y Y.y_ne Y.generated
    Y.inc Y.J' Y.recurrence φ hφ (W := o B.P.w) (fun j : B.T.slots => a j)
    Subtype.val (fun j => by have hj := B.T.positive j j.property; omega)
    z.1 z.2.1 z.2.2.1 z.2.2.2 (Nat.zero_lt_of_lt B.weights.m_large) Y.m_eq
    Z.power (fun h => Z.base.nonzero (congrArg Subtype.val h)) ?_ ?_ hli
  · exact MixedIncidence.taggedTail_natDegree_lt (fun j : B.T.slots => a j) Subtype.val
      (coordinates z) B.six (fun j => B.bound j j.property)
  · rw [taggedTail_eq_oldTagged]
    exact Y.ratio_root_over o (algebraMap Y.K D) (fun _ => rfl) (RingHom.ext fun _ => rfl)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
