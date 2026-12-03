import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

/-! # The normalized discrete valuation at a chosen root-field prime -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain OrdinaryBasisSize
open scoped WithZero

variable {V K E : Type*} [CommRing V] [IsDedekindDomain V] [Field K] [Field E]
    [Algebra V K] [IsFractionRing V K] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [Algebra V E] [IsScalarTower V K E]

/-- The normalized new valuation attached to this very prime of the integral closure. -/
noncomputable def rootBoundaryVal (v : HeightOneSpectrum V)
    (q : v.asIdeal.primesOver (integralClosure V E)) : Valuation E ℤᵐ⁰ := by
  let W := ↥(integralClosure V E)
  letI : IsDedekindDomain W := integralClosure.isDedekindDomain V K E
  letI : IsFractionRing W E := IsIntegralClosure.isFractionRing_of_finite_extension V K E W
  let : Module.IsTorsionFree V E := Module.IsTorsionFree.trans_faithfulSMul V K E
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V E
  let Q : HeightOneSpectrum W := ⟨q.1,q.2.1,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩
  exact Q.valuation E

theorem rootBoundaryVal_restricts (v : HeightOneSpectrum V)
    (q : v.asIdeal.primesOver (integralClosure V E)) (a : K) :
    rootBoundaryVal (K := K) v q (algebraMap K E a) =
      v.valuation K a ^ q.1.ramificationIdx V := by
  let W := ↥(integralClosure V E)
  let : IsDedekindDomain W := integralClosure.isDedekindDomain V K E
  let : IsFractionRing W E := IsIntegralClosure.isFractionRing_of_finite_extension V K E W
  let : Module.IsTorsionFree V E := Module.IsTorsionFree.trans_faithfulSMul V K E
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V E
  let Q : HeightOneSpectrum W := ⟨q.1,q.2.1,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩
  let : Q.asIdeal.LiesOver v.asIdeal := q.2.2
  exact valuation_restricts_of_ramificationIdx v Q rfl a

theorem rootBoundaryVal_surjective (v : HeightOneSpectrum V)
    (q : v.asIdeal.primesOver (integralClosure V E)) :
    Function.Surjective (rootBoundaryVal (K := K) v q) := by
  let W := ↥(integralClosure V E)
  let : IsDedekindDomain W := integralClosure.isDedekindDomain V K E
  let : IsFractionRing W E := IsIntegralClosure.isFractionRing_of_finite_extension V K E W
  let : Module.IsTorsionFree V E := Module.IsTorsionFree.trans_faithfulSMul V K E
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V E
  let Q : HeightOneSpectrum W := ⟨q.1,q.2.1,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩
  exact Q.valuation_surjective E

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
