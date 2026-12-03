import HereditaryAtomicity.DVRBase.SourceDomination

/-!
# Recognizing units and uniformizers by their true coefficient orders

The original DVR uniformizer fixes the normalization. Exact DVR factorization
then recognizes order-zero nonzero coefficients as actual units and order-one
coefficients as actual irreducibles of the same embedded ring.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {K : Type*} [Field K]

/-- An order-zero nonzero coefficient is the literal value of an actual
coefficient-ring unit. The nonzero hypothesis is necessary for the real-order
convention at zero. -/
theorem exists_coefficient_unit_of_order_zero
    (O : Subring K) [IsDiscreteValuationRing O]
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (r : O) (hr : Irreducible r) (hnorm : realValuationOrder w (r : K) = 1)
    (z : O) (hz : z ≠ 0) (hzero : realValuationOrder w (z : K) = 0) :
    ∃ u : Oˣ, (u : O) = z ∧ ((u : O) : K) = (z : K) := by
  obtain ⟨e, u, he, _, hord, _⟩ :=
    exists_normalized_dvr_coefficient_power O r hr w hO hnorm z hz
  have he0 : e = 0 := by
    have : (e : ℝ) = 0 := hord.symm.trans hzero
    exact_mod_cast this
  have hu : ((u : O) : K) = (z : K) := by simpa only [he0, pow_zero, mul_one] using he.symm
  exact ⟨u, Subtype.ext hu, hu⟩

theorem coefficient_isUnit_of_order_zero
    (O : Subring K) [IsDiscreteValuationRing O]
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (r : O) (hr : Irreducible r) (hnorm : realValuationOrder w (r : K) = 1)
    (z : O) (hz : z ≠ 0) (hzero : realValuationOrder w (z : K) = 0) :
    IsUnit z := by
  obtain ⟨u, hu, _⟩ := exists_coefficient_unit_of_order_zero O w hO r hr hnorm z hz hzero
  exact ⟨u, hu⟩

/-- A coefficient of order one is a uniformizer of the original embedded DVR. -/
theorem coefficient_irreducible_of_order_one
    (O : Subring K) [IsDiscreteValuationRing O]
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (r : O) (hr : Irreducible r) (hnorm : realValuationOrder w (r : K) = 1)
    (z : O) (hone : realValuationOrder w (z : K) = 1) :
    Irreducible z := by
  have hz : z ≠ 0 := by
    intro hz
    simp only [hz, ZeroMemClass.coe_zero, realValuationOrder_zero] at hone
    exact zero_ne_one hone
  obtain ⟨e, u, he, _, hord, _⟩ :=
    exists_normalized_dvr_coefficient_power O r hr w hO hnorm z hz
  have he1 : e = 1 := by
    have : (e : ℝ) = 1 := hord.symm.trans hone
    exact_mod_cast this
  have hzprod : z = (u : O) * r := by
    apply Subtype.ext
    simpa only [he1, pow_one, Subring.coe_mul] using he
  rw [hzprod]
  exact (irreducible_isUnit_mul u.isUnit).mpr hr

end HereditaryAtomicity.DVRBase
