import HereditaryAtomicity.PrimeCounterexample.StepanovValuation
import HereditaryAtomicity.PrimeCounterexample.StepanovBasic

/-! # The product formula for the places in the Bombieri–Stepanov argument -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovPlaces

open FunctionField FunctionField.Chart IsDedekindDomain BombieriStepanov
open scoped Polynomial RatFunc WithZero

variable (k K : Type*) [Field k] [Field K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance degreeChartRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

theorem ordZ_placeOrder (P : PlaceA k K) (x : Kˣ) :
    ordZ (placeOrder k K P) (x : K) = principalDivisorA k K (Additive.ofMul x) P := by
  rw [ordZ, placeOrder_eq_principalDivisor]
  rfl

/-- All the finite and infinite places, with their actual residue degrees,
satisfy the degree formula used in the point count. -/
theorem hasDegreeFormula : HasDegreeFormula (placeOrder k K) (placeDegree k K) := by
  classical
  constructor
  · intro f hf
    let u := Units.mk0 f hf
    let D := principalDivisorA k K (Additive.ofMul u)
    have h (P : PlaceA k K) : ordZ (placeOrder k K P) f = D P := ordZ_placeOrder k K P u
    apply D.support.finite_toSet.subset
    intro P hP
    exact Finsupp.mem_support_iff.mpr (h P ▸ hP : D P ≠ 0)
  · intro f hf
    let u := Units.mk0 f hf
    let D := principalDivisorA k K (Additive.ofMul u)
    have h (P : PlaceA k K) : ordZ (placeOrder k K P) f = D P := ordZ_placeOrder k K P u
    simp only [h]
    rw [finsum_eq_sum_of_support_subset _ (s := D.support) (by
      intro P hP
      exact Finsupp.mem_support_iff.mpr fun hD => hP (by simp [hD]))]
    simpa only [deg, Finsupp.sum, mul_comm] using deg_principalDivisorA_eq_zero k K u

variable [Algebra k K] [IsScalarTower k k[X] K]

theorem isResidueRational (P : PlaceA k K) (hP : placeDegree k K P = 1) :
    IsResidueRational (k := k) (placeOrder k K P) :=
  fun _ _ _ hg hfg => cancel_at_degree_one k K P hP hg hfg

end HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
