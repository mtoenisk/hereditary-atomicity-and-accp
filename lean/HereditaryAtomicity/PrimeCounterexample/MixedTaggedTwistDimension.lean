import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricFinite
import HereditaryAtomicity.PrimeCounterexample.MixedParameterDimension
import HereditaryAtomicity.PrimeCounterexample.MixedTwistGeometry
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Dimension and finite type of the fixed arithmetic twist -/

noncomputable section

set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]
variable (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

/-- A nonempty resultant open in the four-parameter space gives an actual
four-dimensional simultaneous root chart over any field of constants. -/
theorem ringKrullDim_chart [Nontrivial (Base e w h slot m n)]
    (hn : 6 < n) (hs : ∀ j, slot j < n) :
    ringKrullDim (Chart e w h slot m n) = 4 := by
  let p := openParameter e w h slot m n
  let S := Base e w h slot m n
  let C := Chart e w h slot m n
  have hp : p ≠ 0 := by
    intro he
    have hu : IsUnit (algebraMap (Coeff k) S p) := IsLocalization.Away.algebraMap_isUnit p
    rw [he, map_zero] at hu
    exact not_isUnit_zero hu
  obtain ⟨hf,_,_⟩ := chart_finite_etale_faithfullyFlat e w h slot m n hn hs
  let : Module.Finite S C := hf
  let : FaithfulSMul S C := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (chart_algebraMap_injective e w h slot m n hn hs)
  exact MixedParameterDimension.ringKrullDim_finite_faithful (B := C) p hp

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity
open scoped TensorProduct

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    {r d : I → ℕ} [Fintype I] [Fintype J] (D : Family K E I J r d)
    [Nontrivial D.ParameterRing]
    [kparam : Algebra K D.ParameterRing]
    [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
      (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
    [kchart : Algebra K D.SheetRing]
    [@IsScalarTower K D.ParameterRing D.SheetRing kparam.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    [eparam : Algebra E D.ParameterRing]
    [@IsScalarTower E (Coeff E) D.ParameterRing Algebra.toSMul
      (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul eparam.toSMul]
    [echart : Algebra E D.SheetRing]
    [@IsScalarTower E D.ParameterRing D.SheetRing eparam.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
    [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]
    (v : ∀ i, Coset (d i) (r i)) (period : nextNumber r d v ^ Module.finrank K E = 1)

/-- Every arithmetic twist in the Frobenius coset has dimension four over the
original constants, including when the group order is divisible by the characteristic. -/
theorem ringKrullDim_twist : ringKrullDim (D.Twist v period) = 4 :=
  (MixedAffineDescent.ringKrullDim_field_baseChange (K := K) (D.Twist v period) E).trans
    ((ringKrullDim_eq_of_ringEquiv (MixedAffineDescent.baseChangeEquiv (D.action v period)).toRingEquiv).trans
      (ringKrullDim_chart D.e D.w D.h D.slot D.m D.n D.large D.slots))

/-- The fixed coefficient algebra of the actual arithmetic twist is of finite type. -/
theorem twist_finiteType : Algebra.FiniteType K (D.Twist v period) := by
  let : Algebra.FiniteType E D.ParameterRing := Algebra.FiniteType.trans (S := Coeff E) inferInstance inferInstance
  let : Module.Finite D.ParameterRing D.SheetRing :=
    (chart_finite_etale_faithfullyFlat D.e D.w D.h D.slot D.m D.n D.large D.slots).1
  let : Algebra.FiniteType E D.SheetRing := Algebra.FiniteType.trans (S := D.ParameterRing) inferInstance inferInstance
  let e := MixedAffineDescent.baseChangeEquiv (D.action v period)
  let : Algebra.FiniteType E (E ⊗[K] D.Twist v period) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat E

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
