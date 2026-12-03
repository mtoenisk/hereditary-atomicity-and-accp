import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform loss for a derivation at a divisorial place

A common denominator for the image of the module of differentials clears the
derivation on the valuation ring. Multiplying by one uniformizer additionally
clears every logarithmic derivative in the fraction field.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F)
    [Algebra k V] [IsScalarTower k V F]

/-- Finite generation of the differentials supplies one denominator for the
values of the derivation on all elements of the valuation ring. -/
theorem exists_derivation_denominator [Module.Finite V (KaehlerDifferential k V)]
    (δ : Derivation k F F) : ∃ d : V, d ≠ 0 ∧ ∀ x : V, (d : F) * δ (x : F) ∈ V := by
  let D := δ.compAlgebraMap V
  let L := D.liftKaehlerDifferential
  obtain ⟨d, hd, hc⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors V) (Submodule.fg_range L)
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun x => ?_⟩
  obtain ⟨r, hr⟩ := hc _ ⟨KaehlerDifferential.D k V x, D.liftKaehlerDifferential_comp_D x⟩
  have heq : (r : F) = (d : F) * δ (x : F) := hr
  exact heq ▸ r.property

/-- At a DVR one further uniformizer clears the logarithmic derivatives of
all nonzero elements of the entire fraction field. -/
theorem exists_logDerivative_denominator [IsDiscreteValuationRing V]
    [Module.Finite V (KaehlerDifferential k V)] (δ : Derivation k F F) :
    ∃ d : V, d ≠ 0 ∧ ∀ x : F, (d : F) * (δ x / x) ∈ V := by
  obtain ⟨d, hd, h⟩ := exists_derivation_denominator V δ
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  refine ⟨d * π, mul_ne_zero hd hπ.ne_zero, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  let y : F := (u : V)
  let z : F := π
  have hy : y ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
  have hz : z ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  have hinv : y⁻¹ ∈ V := by
    convert (u⁻¹.val).property using 1
    exact (map_units_inv V.subtype u).symm
  have hid : x = y * z ^ n := by simpa only [Units.smul_def, Algebra.smul_def, ValuationSubring.algebraMap_apply, y, z] using hu
  have hformula : (d * π : V) * (δ x / x) =
      z * ((d : F) * δ y) * y⁻¹ + n • ((d : F) * δ z) := by
    rw [hid, δ.leibniz, δ.leibniz_zpow, zpow_sub₀ hz, zpow_one]
    change ((d : F) * z) * ((y * (n • ((z ^ n / z) * δ z)) + z ^ n * δ y) /
      (y * z ^ n)) = _
    simp only [zsmul_eq_mul]
    field_simp
    ring
  rw [hformula]
  exact V.toSubring.add_mem (V.toSubring.mul_mem (V.toSubring.mul_mem π.property (h u)) hinv)
    (V.toSubring.zsmul_mem (h π) n)

/-- A single multiplicative loss bound holds at every element of the field.
For an essentially finite type valuation ring, finite generation of the
Kähler differentials is a mathlib instance. -/
theorem exists_valuation_derivation_loss [IsDiscreteValuationRing V]
    [Module.Finite V (KaehlerDifferential k V)] (δ : Derivation k F F) :
    ∃ d : V, d ≠ 0 ∧ ∀ x : F,
      V.valuation (δ x) ≤ (V.valuation (d : F))⁻¹ * V.valuation x := by
  obtain ⟨d, hd, h⟩ := exists_logDerivative_denominator V δ
  refine ⟨d, hd, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hvd : 0 < V.valuation (d : F) :=
    zero_lt_iff.mpr ((map_ne_zero V.valuation).mpr (fun e => hd (Subtype.ext e)))
  have hvx : 0 < V.valuation x := zero_lt_iff.mpr ((map_ne_zero V.valuation).mpr hx)
  have hc := (V.valuation_le_one_iff _).mpr (h x)
  rw [map_mul, map_div₀, ← mul_div_assoc, div_le_one₀ hvx] at hc
  exact (le_inv_mul_iff₀ hvd).mpr hc

end HereditaryAtomicity.AffinePerfection
