import HereditaryAtomicity.ValuationAlgebra.IntegralClosure
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-!
# Integral orders at the prolongations of a discrete valuation

In the separable subextension, the valuation ring is a localization of the
Noetherian integral closure. For the remaining purely inseparable extension,
a single Frobenius power descends to the separable subfield. Pulling back its
integer-valued valuation realizes the upstairs ring as a discrete valuation ring.

The separable argument uses the localization proof from
`BoundaryValuations/ValuationTheory/IntegralClosure.lean`.
-/

namespace HereditaryAtomicity.ValuationAlgebra

open scoped WithZero
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem exists_nonzero_mem_nonunits_of_restriction
    (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = V) :
    ∃ x : L, x ≠ 0 ∧ x ∈ W.nonunits := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_prime V
  have ha0 : (a : K) ≠ 0 := fun h => ha.ne_zero (Subtype.ext h)
  refine ⟨algebraMap K L (a : K), (map_ne_zero _).mpr ha0, ?_⟩
  rw [← mem_nonunits_comap, hW, V.coe_mem_nonunits_iff]
  exact ha.not_isUnit

private theorem isDVR_of_separable [FiniteDimensional K L]
    (V : ValuationSubring K) [IsDiscreteValuationRing V]
    [Algebra V L] [IsScalarTower V K L] [Algebra.IsSeparable K L]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = V) :
    IsDiscreteValuationRing W := by
  let : IsNoetherianRing (integralClosure V L) :=
    integralClosure.isNoetherianRing (A := V) (K := K) L
  let := (integralClosureToProlongation V W hW).toAlgebra
  have : IsLocalization (prolongationCenter V W hW).primeCompl W :=
    isLocalization_integralClosure_prolongation V W hW
  let : IsNoetherianRing W := IsLocalization.isNoetherianRing
    (prolongationCenter V W hW).primeCompl W inferInstance
  have hnf : ¬IsField W := by
    intro hfield
    let := hfield.toField
    obtain ⟨x, hx, hxm⟩ := exists_nonzero_mem_nonunits_of_restriction V W hW
    let b : W := ⟨x, W.nonunits_subset hxm⟩
    have hb : b ≠ 0 := fun h => hx (congrArg Subtype.val h)
    exact (W.coe_mem_nonunits_iff.mp hxm) (isUnit_iff_ne_zero.mpr hb)
  exact ((IsDiscreteValuationRing.TFAE W hnf).out 2 1).mp (inferInstance : ValuationRing W)

/-- The normalized DVR valuation recovers the original valuation subring. -/
private theorem dvrValuationSubring (V : ValuationSubring K) [IsDiscreteValuationRing V] :
    ((IsDiscreteValuationRing.maximalIdeal V).valuation K).valuationSubring = V := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact a.property
  · intro hx
    exact (IsDiscreteValuationRing.maximalIdeal V).valuation_le_one (K := K) (⟨x, hx⟩ : V)

private theorem isDVR_of_purelyInseparable [FiniteDimensional K L] [IsPurelyInseparable K L]
    (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = V) :
    IsDiscreteValuationRing W := by
  let q := ringExpChar K
  let n := IsPurelyInseparable.exponent K L
  let f := IsPurelyInseparable.iterateFrobenius K L q (n := n) le_rfl
  let v := (IsDiscreteValuationRing.maximalIdeal V).valuation K
  let w := v.comap f
  have hw : w.valuationSubring = W := by
    ext x
    change f x ∈ v.valuationSubring ↔ x ∈ W
    rw [dvrValuationSubring, ← hW]
    change algebraMap K L (f x) ∈ W ↔ x ∈ W
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact pow_mem_iff W x (expChar_pow_pos K q n).ne'
  have : w.IsNontrivial := by
    obtain ⟨x, hx, hxm⟩ := exists_nonzero_mem_nonunits_of_restriction V W hW
    rw [← hw] at hxm
    refine ⟨⟨x, (map_ne_zero w).mpr hx, ?_⟩⟩
    intro heq
    apply (w.valuationSubring.mem_nonunits_iff_or.mp hxm).resolve_left hx
    change w x⁻¹ ≤ 1
    rw [map_inv₀, heq, inv_one]
  rw [← hw]
  infer_instance

/-- Every prolongation of a discrete valuation through a finite field extension
is a DVR, including extensions of inseparable degree greater than one. -/
theorem isDiscreteValuationRing_of_mem_extensionFiber [FiniteDimensional K L]
    (V : ValuationSubring K) [IsDiscreteValuationRing V] (W : ValuationSubring L)
    (hW : W ∈ extensionFiber (algebraMap K L) V) : IsDiscreteValuationRing W := by
  let S := separableClosure K L
  let U := W.comap (algebraMap S L)
  have hU : U.comap (algebraMap K S) = V := by
    change (W.comap _).comap _ = _
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K S L]
    exact hW
  let : Algebra V S := ((algebraMap K S).comp V.subtype).toAlgebra
  let : IsScalarTower V K S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsDiscreteValuationRing U := isDVR_of_separable V U hU
  exact isDVR_of_purelyInseparable U W rfl

/-- Signed order, positive at zeros, written as a multiplicative homomorphism
on the nonzero field elements. -/
noncomputable def signedOrder (V : ValuationSubring K) [IsDiscreteValuationRing V] :
    Kˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd
    (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal V).valuation K u))
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add, Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp)]
    simp [mul_comm]

theorem signedOrder_nonneg_iff (V : ValuationSubring K) [IsDiscreteValuationRing V] (u : Kˣ) :
    0 ≤ (signedOrder V u).toAdd ↔ (u : K) ∈ V := by
  change 0 ≤ -WithZero.log ((IsDiscreteValuationRing.maximalIdeal V).valuation K u) ↔ _
  rw [neg_nonneg, WithZero.log_le_iff_le_exp (by simp), WithZero.exp_zero]
  change _ ∈ ((IsDiscreteValuationRing.maximalIdeal V).valuation K).valuationSubring ↔ _
  rw [dvrValuationSubring]

theorem signedOrder_eq_zero_iff (V : ValuationSubring K) [IsDiscreteValuationRing V] (u : Kˣ) :
    (signedOrder V u).toAdd = 0 ↔ u ∈ V.unitGroup := by
  let v := (IsDiscreteValuationRing.maximalIdeal V).valuation K
  have hu : v u ≠ 0 := (map_ne_zero v).mpr u.ne_zero
  change -WithZero.log (v u) = 0 ↔ _
  rw [neg_eq_zero]
  conv_rhs => rw [← dvrValuationSubring V, Valuation.mem_unitGroup_iff]
  change (v u).log = 0 ↔ v u = 1
  constructor
  · intro h
    simpa only [WithZero.exp_log hu, WithZero.exp_zero] using congrArg WithZero.exp h
  · intro h
    rw [h, WithZero.log_one]

end HereditaryAtomicity.ValuationAlgebra
