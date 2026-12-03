import HereditaryAtomicity.DVRBase.CoefficientAnchor

/-!
# Fraction fields and Jacobson elements under coefficient restriction

The fraction-field part of RES is elementary: a nonzero common coefficient in
the Jacobson radical of a domain of dimension at most one clears every ambient
fraction by a power. No Prüfer or Bézout conclusion is assumed here.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {L F : Type*} [Field L] [Field F]

/-- Every Jacobson element belongs to the radical of any nonzero principal
ideal in a domain of dimension at most one. -/
theorem jacobson_le_radical_span_of_dimensionLEOne
    {A : Type*} [CommRing A] [IsDomain A] [Ring.KrullDimLE 1 A]
    (b : A) (hb : b ≠ 0) :
    Ideal.jacobson (⊥ : Ideal A) ≤ (Ideal.span {b}).radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hP, hp⟩
  have hbP : b ∈ P := hP (Ideal.subset_span (Set.mem_singleton b))
  have hP0 : P ≠ ⊥ := by
    intro h
    exact hb (by simpa only [h, Ideal.mem_bot] using hbP)
  exact sInf_le ⟨bot_le, hp.isMaximal_of_ne_bot hP0⟩

/-- Powers of a Jacobson element clear every fraction in dimension at most
one. This is the actual field-valued denominator assertion. -/
theorem exists_jacobson_power_mul_mem
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (x : B) (hx : x ∈ Ideal.jacobson (⊥ : Ideal B)) (y : F) :
    ∃ n : ℕ, (x : F) ^ n * y ∈ B := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective B y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := Subtype.coe_ne_coe.mpr hb0
  have hxrad := jacobson_le_radical_span_of_dimensionLEOne b hb0 hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hxrad
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
  have hpow : (x : F) ^ n = (b : F) * (c : F) := congrArg B.subtype hc
  refine ⟨n, ?_⟩
  have he : (x : F) ^ n * y = (c : F) * (a : F) := by
    change (a : F) / (b : F) = y at hab
    rw [← hab, hpow]
    field_simp
  rw [he]
  exact B.mul_mem c.property a.property

/-- The literal coefficient restriction has the full coefficient field as its
fraction field once a nonzero coefficient lies in the original Jacobson radical.
This needs no algebraicity, Prüfer property or Bézout assumption. -/
theorem isFractionRing_coefficientRestriction
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (g : L →+* F) (x : L) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B)) :
    IsFractionRing (B.comap g) L := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨n, hn⟩ := exists_jacobson_power_mul_mem B ⟨g x, hxB⟩ hxJ (g z)
  have ha : x ^ n * z ∈ B.comap g := by
    change g (x ^ n * z) ∈ B
    simpa only [map_mul, map_pow] using hn
  have hb : x ^ n ∈ B.comap g := by
    change g (x ^ n) ∈ B
    rw [map_pow]
    exact B.pow_mem hxB n
  refine ⟨⟨x ^ n * z, ha⟩, ⟨x ^ n, hb⟩, ?_⟩
  change z = (x ^ n * z) / x ^ n
  exact (mul_div_cancel_left₀ z (pow_ne_zero n hx0)).symm

/-- Actual Jacobson membership descends to the restriction along a field
embedding: the needed inverse stays in both B and the coefficient field. -/
theorem mem_jacobson_coefficientRestriction
    (B : Subring F) (g : L →+* F) (x : L) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B)) :
    (⟨x, hxB⟩ : B.comap g) ∈ Ideal.jacobson (⊥ : Ideal (B.comap g)) := by
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  let z : L := x * (y : L) + 1
  let yB : B := ⟨g (y : L), y.property⟩
  have hu := Ideal.mem_jacobson_bot.mp hxJ yB
  obtain ⟨u, hu⟩ := hu
  have huF : (u : F) = g z := by
    have he := congrArg B.subtype hu
    change (u : F) = g x * g (y : L) + 1 at he
    simpa only [z, map_add, map_mul, map_one] using he
  have hz0 : z ≠ 0 := by
    intro hz
    have hu0 : (u : F) ≠ 0 := (u.isUnit.map B.subtype).ne_zero
    exact hu0 (by rw [huF, hz, map_zero])
  have hzinv : z⁻¹ ∈ B.comap g := by
    change g z⁻¹ ∈ B
    rw [map_inv₀, ← huF]
    change (B.subtype (u : B))⁻¹ ∈ B
    rw [← map_units_inv B.subtype u]
    exact ((u⁻¹ : Bˣ) : B).property
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨z⁻¹, hzinv⟩, ?_⟩
  apply Subtype.ext
  change z * z⁻¹ = 1
  exact mul_inv_cancel₀ hz0

/-- A nonzero common Jacobson coefficient remains nonzero in the actual
Jacobson radical of the restriction ring. -/
theorem jacobson_coefficientRestriction_ne_bot
    (B : Subring F) (g : L →+* F) (x : L) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B)) :
    Ideal.jacobson (⊥ : Ideal (B.comap g)) ≠ ⊥ := by
  intro he
  have hx := mem_jacobson_coefficientRestriction B g x hxB hxJ
  rw [he, Ideal.mem_bot] at hx
  exact hx0 (congrArg (B.comap g).subtype hx)

/-- Actual IC with the fraction-field part of RES discharged. Only the
Bézout property of the literal restriction remains as the separate RES input. -/
theorem exists_coefficient_anchor_pruefer_of_bezout
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (g : L →+* F) [IsBezout (B.comap g)]
    (P₀ : MaximalSpectrum B) (v : Valuation F ℝ≥0)
    (hv : v.valuationSubring = prueferMaximalValuation B hB P₀)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (m : ℕ) (hm : 0 < m)
    (hr : realValuationOrder v (g r) = 1)
    (hx : realValuationOrder v (g x) = m) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder v (g π) = 1 ∧ g (π ^ m / x) ∈ B := by
  let := isFractionRing_coefficientRestriction B g x hx0 hxB hxJ
  exact exists_coefficient_anchor_pruefer B hB hfield g P₀ v hv r x hr0 hx0 hxB hxJ m hm hr hx

end HereditaryAtomicity.DVRBase
