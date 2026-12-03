import HereditaryAtomicity.AffinePerfection.PerfectedValuation
import HereditaryAtomicity.AffinePerfection.TransverseOrders
import HereditaryAtomicity.AffinePerfection.ExtensionOrder
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Rational normalized valuations on perfected marked sections

A discrete valuation ring at a marked point gives an integer order on its
actual function field. Its purely inseparable extension has rational order.
On restriction to the original function field its valuation ring is exactly
the original discrete valuation ring inside that field.
-/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

open scoped WithZero

variable {F : Type*} [Field F]

private def additiveOrderValue (v : Valuation F ℤᵐ⁰) (x : F) : WithTop ℤ := by
  classical
  exact if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

/-- A normalized multiplicative integer valuation written as an additive
order, positive at zeros. -/
def integerAdditiveOrder (v : Valuation F ℤᵐ⁰) : AddValuation F (WithTop ℤ) := by
  apply AddValuation.of (additiveOrderValue v)
  · simp [additiveOrderValue]
  · simp [additiveOrderValue]
  · intro x y
    by_cases hx : x=0
    · subst x; rw [zero_add]; exact min_le_right _ _
    by_cases hy : y=0
    · subst y; rw [add_zero]; exact min_le_left _ _
    by_cases hs : x+y=0
    · simp [hs,additiveOrderValue]
    have h := v.map_add x y
    rw [le_max_iff] at h
    simp only [additiveOrderValue, hx, hy, hs, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
    rcases h with h | h
    · exact min_le_of_left_le (neg_le_neg ((WithZero.log_le_log (v.ne_zero_iff.mpr hs) (v.ne_zero_iff.mpr hx)).mpr h))
    · exact min_le_of_right_le (neg_le_neg ((WithZero.log_le_log (v.ne_zero_iff.mpr hs) (v.ne_zero_iff.mpr hy)).mpr h))
  · intro x y
    by_cases hx : x=0
    · simp [hx,additiveOrderValue]
    by_cases hy : y=0
    · simp [hy,additiveOrderValue]
    simp [additiveOrderValue, hx, hy, map_mul, WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy), add_comm]

theorem integerAdditiveOrder_subring (v : Valuation F ℤᵐ⁰) :
    (integerAdditiveOrder v).toValuation.valuationSubring = v.valuationSubring := by
  ext x
  by_cases hx : x=0
  · simp [hx]
  change 0 ≤ additiveOrderValue v x ↔ v x ≤ 1
  unfold additiveOrderValue
  simp only [hx, ↓reduceIte]
  rw [ ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg,
    WithZero.log_le_iff_le_exp (v.ne_zero_iff.mpr hx), WithZero.exp_zero]

/-- The valuation subring on the ordinary field is unchanged by the
normalized rational extension of its additive order. -/
theorem perfectedAddValuation_comap_subring (p : ℕ) [Fact p.Prime] [CharP F p]
    (L : Type*) [Field L] [Algebra F L] [IsPurelyInseparable F L] (v : AddValuation F (WithTop ℤ)) :
    ((perfectedAddValuation p F L v).toValuation.comap (algebraMap F L)).valuationSubring =
      v.toValuation.valuationSubring := by
  ext x
  by_cases hx : x=0
  · simp [hx]
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  change 0 ≤ perfectedAddValuation p F L v (algebraMap F L x) ↔ 0 ≤ v x
  rw [perfectedAddValuation_algebraMap p F L v x n hn.symm, ← hn]
  norm_cast

/-- The ordinary integer-valued place and the normalized DVR fraction
order agree on every nonzero function. -/
theorem integerAdditiveOrder_dvr_unit (S : Type*) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra S F] [IsFractionRing S F] (u : Fˣ) :
    integerAdditiveOrder ((IsDiscreteValuationRing.maximalIdeal S).valuation F) (u : F) =
      ((dvrFractionOrder S F u).toAdd : ℤ) := by
  let v := (IsDiscreteValuationRing.maximalIdeal S).valuation F
  change additiveOrderValue v (u : F) = _
  have he : ((dvrFractionOrder S F u : Multiplicative ℤ) : ℤᵐ⁰) = Ring.ordFrac S (u : F) :=
    WithZero.coe_unitsWithZeroEquiv_eq_units_val _
  have hlog := congrArg WithZero.log he
  rw [Ring.ordFrac_eq_valuation_inv, WithZero.log_inv] at hlog
  simp only [additiveOrderValue, u.ne_zero, ↓reduceIte]
  exact congrArg (fun n : ℤ => (n : WithTop ℤ)) hlog.symm

/-- Integer additive order on the original function field of a detecting
DVR, with the original valuation subring. -/
def detectingMarkOrder (W : ValuationSubring F) [IsDiscreteValuationRing W] :
    AddValuation F (WithTop ℤ) :=
  integerAdditiveOrder ((IsDiscreteValuationRing.maximalIdeal W).valuation F)

theorem detectingMarkOrder_subring (W : ValuationSubring F) [IsDiscreteValuationRing W] :
    (detectingMarkOrder W).toValuation.valuationSubring = W := by
  ext x
  by_cases hx : x=0
  · simp [hx]
  let u := Units.mk0 x hx
  change 0 ≤ additiveOrderValue _ x ↔ x ∈ W
  simp only [additiveOrderValue, hx, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact ValuationAlgebra.signedOrder_nonneg_iff W u

theorem detectingMarkOrder_positive_iff (W : ValuationSubring F) [IsDiscreteValuationRing W] (x : F) :
    0 < detectingMarkOrder W x ↔ x ∈ W.nonunits := by
  convert! (detectingMarkOrder W).toValuation.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one
    (x := x) using 1
  rw [detectingMarkOrder_subring]
  exact W.mem_nonunits_iff

/-- The normalized rational order of an ordinary detecting DVR can be
compared directly with the preserved Cartier order on a section. -/
theorem perfected_detectingMarkOrder_of_pow
    (p : ℕ) [Fact p.Prime] [CharP F p] {L : Type*} [Field L] [Algebra F L] [IsPurelyInseparable F L]
    (W : ValuationSubring F) [IsDiscreteValuationRing W] {x : L} (u : Fˣ) {d : ℕ}
    (hu : algebraMap F L (u : F) = x^p^d) :
    perfectedAddValuation p F L (detectingMarkOrder W) x =
      (((dvrFractionOrder W F u).toAdd : ℚ)/(p:ℚ)^d : ℚ) :=
  perfectedAddValuation_of_pow p F L _ hu (integerAdditiveOrder_dvr_unit W u)

/-- Every ratio selected by MARKS has genuinely positive rational marked
order in the perfected field, regardless of the ordinary level representing it. -/
theorem perfected_detectingMarkOrder_positive_of_pow
    (p : ℕ) [Fact p.Prime] [CharP F p] {L : Type*} [Field L] [Algebra F L] [IsPurelyInseparable F L]
    (W : ValuationSubring F) [IsDiscreteValuationRing W] {x : L} (u : Fˣ) {d : ℕ}
    (hu : algebraMap F L (u : F) = x^p^d) (hm : (u : F) ∈ W.nonunits) :
    0 < perfectedAddValuation p F L (detectingMarkOrder W) x := by
  let n := (ValuationAlgebra.signedOrder W u).toAdd
  have hval : detectingMarkOrder W u = (n : ℤ) := by
    change additiveOrderValue _ (u : F) = _
    simp only [additiveOrderValue, u.ne_zero, ↓reduceIte]
    rfl
  rw [perfectedAddValuation_of_pow p F L _ hu hval, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have hpos := (detectingMarkOrder_positive_iff W (u : F)).mpr hm
  rw [hval, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
  exact div_pos (Int.cast_pos.mpr hpos) (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)

/-- The rational order at a DVR in an ordinary subfield, prolonged through
the purely inseparable overfield. -/
def perfectedDvrMark (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] (F : Subfield Ω)
    [CharP F p] [IsPurelyInseparable F Ω] (S : Type*) [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra S F] [IsFractionRing S F] : AddValuation Ω (WithTop ℚ) :=
  perfectedAddValuation p F Ω (integerAdditiveOrder ((IsDiscreteValuationRing.maximalIdeal S).valuation F))

section Mark

variable (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] (F : Subfield Ω)
    [CharP F p] [IsPurelyInseparable F Ω] (S : Type*) [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra S F] [IsFractionRing S F]

theorem perfectedDvrMark_comap_subring :
    ((perfectedDvrMark p F S).toValuation.comap F.subtype).valuationSubring =
      ((IsDiscreteValuationRing.maximalIdeal S).valuation F).valuationSubring :=
  (perfectedAddValuation_comap_subring p Ω _).trans (integerAdditiveOrder_subring _)

/-- The marked local ring and the restriction of the extended valuation ring
are canonically identified by their inclusions in the function field. -/
def perfectedDvrMarkRingEquiv :
    S ≃+* ((perfectedDvrMark p F S).toValuation.comap F.subtype).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring.trans (RingEquiv.subringCongr
    (congrArg ValuationSubring.toSubring (perfectedDvrMark_comap_subring p F S).symm))

theorem perfectedDvrMarkRingEquiv_coe (a : S) :
    ((perfectedDvrMarkRingEquiv p F S a : _) : F) = algebraMap S F a := rfl

/-- Evaluation at a specified ordinary representative recovers its signed
DVR order with the Frobenius denominator, including negative orders. -/
theorem perfectedDvrMark_of_pow {x : Ω} (u : Fˣ) {d : ℕ} (hu : ((u : F) : Ω) = x^p^d) :
    perfectedDvrMark p F S x = (((dvrFractionOrder S F u).toAdd : ℚ)/(p:ℚ)^d : ℚ) := by
  exact perfectedAddValuation_of_pow p F Ω _ hu (integerAdditiveOrder_dvr_unit S u)

/-- A uniformizer has normalized marked order one. -/
theorem perfectedDvrMark_uniformizer {t : S} (ht : Irreducible t) :
    perfectedDvrMark p F S ((algebraMap S F t : F) : Ω) = 1 := by
  let u := Units.mk0 (algebraMap S F t) ((map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr ht.ne_zero)
  have h := perfectedDvrMark_of_pow p F S (d := 0) (x := (algebraMap S F t : F)) u (by simp [u])
  have he : ((dvrFractionOrder S F u : Multiplicative ℤ) : ℤᵐ⁰) = Ring.ordFrac S (u : F) :=
    WithZero.coe_unitsWithZeroEquiv_eq_units_val _
  rw [show (u : F) = algebraMap S F t from rfl, Ring.ordFrac_irreducible ht] at he
  have ho : (dvrFractionOrder S F u).toAdd = 1 := congrArg WithZero.log he
  simpa [ho] using h

/-- All geometric hypotheses on the restricted marked valuation come from
the ordinary DVR. -/
theorem geometric_perfectedDvrMark (k : Type*) [Field k] [Algebra k F] [Algebra k S]
    [IsScalarTower k S F] [Algebra.EssFiniteType k S] :
    let W := ((perfectedDvrMark p F S).toValuation.comap F.subtype).valuationSubring
    IsDiscreteValuationRing W ∧ ∃ _ : Algebra k W, IsScalarTower k W F ∧ Algebra.EssFiniteType k W := by
  let W := ((perfectedDvrMark p F S).toValuation.comap F.subtype).valuationSubring
  let e := perfectedDvrMarkRingEquiv p F S
  let alg := (e.toRingHom.comp (algebraMap k S)).toAlgebra
  let f : S →ₐ[k] W := {e.toRingHom with commutes' := fun _ => rfl}
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e, alg,
    IsScalarTower.of_algebraMap_eq (fun a => IsScalarTower.algebraMap_apply k S F a),
    Algebra.EssFiniteType.of_surjective f e.surjective⟩

/-- At an actual prime of the section chart, the coordinate ring maps to the
marked valuation ring, and the boundary coordinate ring injects into the
residue field. Both maps are the usual reduction and inclusion on elements. -/
theorem exists_perfectedDvrMark_prime_maps
    (A : Type*) [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] [Algebra A F]
    [Algebra (Localization.AtPrime q) F] [IsFractionRing (Localization.AtPrime q) F]
    [IsScalarTower A (Localization.AtPrime q) F] :
    let W := ((perfectedDvrMark p F (Localization.AtPrime q)).toValuation.comap F.subtype).valuationSubring
    ∃ (b : A →+* W) (r : A ⧸ q →+* IsLocalRing.ResidueField W), Function.Injective r ∧
      (∀ a, (b a : F) = algebraMap A F a) ∧ ∀ a, r (Ideal.Quotient.mk q a) = IsLocalRing.residue W (b a) := by
  let T := Localization.AtPrime q
  let W := ((perfectedDvrMark p F T).toValuation.comap F.subtype).valuationSubring
  let e := perfectedDvrMarkRingEquiv p F T
  let e' := IsLocalRing.ResidueField.mapEquiv e
  refine ⟨e.toRingHom.comp (algebraMap A T), e'.toRingHom.comp (algebraMap (A ⧸ q) q.ResidueField),
    e'.injective.comp (IsFractionRing.injective _ _), fun a => (IsScalarTower.algebraMap_apply A T F a).symm, ?_⟩
  intro a
  rfl

end Mark
end HereditaryAtomicity.AffinePerfection
