import HereditaryAtomicity.PrimeCounterexample.CurveRationalResidue

/-! # Additive orders at the finite and infinite places of a function field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovPlaces

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc WithZero

/-- A zero multiplicative value has order infinity. On nonzero values the order
is the negative logarithm, so that zeros of a function have positive order. -/
def vanishingOrder (a : ℤᵐ⁰) : WithTop ℤ := if a = 0 then ⊤ else ↑(-a.log)

theorem vanishingOrder_le_iff {a b : ℤᵐ⁰} :
    vanishingOrder a ≤ vanishingOrder b ↔ b ≤ a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [vanishingOrder, ha, hb]
  change ((-a.log : ℤ) : WithTop ℤ) ≤ ↑(-b.log) ↔ _
  rw [WithTop.coe_le_coe, neg_le_neg_iff, WithZero.log_le_log hb ha]

theorem vanishingOrder_lt_iff {a b : ℤᵐ⁰} :
    vanishingOrder a < vanishingOrder b ↔ b < a := by
  rw [lt_iff_not_ge, vanishingOrder_le_iff, not_le]

theorem vanishingOrder_injective : Function.Injective vanishingOrder := by
  intro a b h
  exact le_antisymm (vanishingOrder_le_iff.mp h.ge) (vanishingOrder_le_iff.mp h.le)

variable {K : Type*} [Field K]

/-- Convert the normalized multiplicative valuation to the additive normalization
in which an integral uniformizer has order one. -/
def additiveValuation (v : Valuation K ℤᵐ⁰) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun f => vanishingOrder (v f)) (by simp [vanishingOrder])
    (by simp [vanishingOrder]) (by
      intro f g
      rcases le_total (v f) (v g) with h | h
      · apply min_le_of_right_le
        exact vanishingOrder_le_iff.mpr ((v.map_add f g).trans (max_eq_right h).le)
      · apply min_le_of_left_le
        exact vanishingOrder_le_iff.mpr ((v.map_add f g).trans (max_eq_left h).le)) (by
      intro f g
      by_cases hf : f = 0 <;> by_cases hg : g = 0 <;>
        simp [hf, hg, vanishingOrder, map_mul, WithZero.log_mul, v.ne_zero_iff, add_comm])

theorem additiveValuation_apply (v : Valuation K ℤᵐ⁰) (f : K) :
    additiveValuation v f = vanishingOrder (v f) := rfl

variable (k K : Type*) [Field k] [Field K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance valuationChartRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The order attached to either chart of the normalized projective line. -/
def placeOrder (P : PlaceA k K) := additiveValuation (placeValuation k K P)

theorem placeOrder_eq_principalDivisor (P : PlaceA k K) (x : Kˣ) :
    placeOrder k K P (x : K) = ↑(principalDivisorA k K (Additive.ofMul x) P) := by
  change vanishingOrder (placeValuation k K P (x : K)) = _
  have hv : placeValuation k K P (x : K) = WithZero.exp (-(principalDivisorA k K (Additive.ofMul x) P)) :=
    placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul x) P
  rw [hv]
  simp [vanishingOrder]

variable [Algebra k K] [IsScalarTower k k[X] K]

/-- The ordinary residue field of either chart is the constant field when the
coordinate place has degree one. -/
theorem cancel_at_degree_one (P : PlaceA k K) (hP : placeDegree k K P = 1)
    {f g : K} (hg : g ≠ 0) (hfg : placeOrder k K P f = placeOrder k K P g) :
    ∃ c : k, placeOrder k K P f < placeOrder k K P (f - algebraMap k K c * g) := by
  have hval : placeValuation k K P f = placeValuation k K P g :=
    vanishingOrder_injective hfg
  obtain ⟨c, hc⟩ : ∃ c : k, placeValuation k K P (f - algebraMap k K c * g) <
      placeValuation k K P f := by
    rcases P with w | w
    · let : Field (ringOfIntegers k K ⧸ w.asIdeal) := Ideal.Quotient.field _
      have : Module.Free k (ringOfIntegers k K ⧸ w.asIdeal) := Module.Free.of_divisionRing k _
      exact CurveRationalResidue.exists_cancel_at_prime w
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hP).2 hg hval
    · let : Field (infiniteIntegers k K ⧸ w.asIdeal) := Ideal.Quotient.field _
      have : Module.Free k (infiniteIntegers k K ⧸ w.asIdeal) := Module.Free.of_divisionRing k _
      exact CurveRationalResidue.exists_cancel_at_prime w
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hP).2 hg hval
  exact ⟨c, vanishingOrder_lt_iff.mpr hc⟩

end HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
