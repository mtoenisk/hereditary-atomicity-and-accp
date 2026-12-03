import HereditaryAtomicity.DVRBase.DatumDiscreteness
import HereditaryAtomicity.DVRBase.LocalCertificate
import HereditaryAtomicity.DVRBase.CoefficientRestrictionCompact

/-!
# Finite enlargement of an actual admissible datum

The coefficient field is enlarged inside the original ambient field by one
specified element. Its intersection with the original valuation ring remains
a DVR; the original place and the original field embedding are retained.
-/

noncomputable section

namespace HereditaryAtomicity.DVRBase

open scoped NNReal

variable {K : Type*} [Field K]

/-- The canonical coefficient fraction field acts through the actual embedding. -/
@[instance_reducible] def datumFractionAlgebra (O : Subring K) :
    Algebra (FractionRing O) K := (coefficientFractionEmbedding O).toAlgebra

attribute [local instance] datumFractionAlgebra

/-- The literal simple enlargement of the coefficient fraction field. -/
abbrev datumField (O : Subring K) (x : K) : IntermediateField (FractionRing O) K :=
  IntermediateField.adjoin (FractionRing O) {x}

theorem datumField_mem (O : Subring K) (x : K) : x ∈ datumField O x :=
  IntermediateField.mem_adjoin_simple_self _ _

theorem coefficient_le_datumField (O : Subring K) (x : K) :
    O ≤ (datumField O x).toSubfield.toSubring := by
  intro a ha
  have h := (datumField O x).algebraMap_mem (algebraMap O (FractionRing O) ⟨a, ha⟩)
  change coefficientFractionEmbedding O (algebraMap O (FractionRing O) ⟨a, ha⟩) ∈
    (datumField O x).toSubfield.toSubring at h
  simpa only [coefficientFractionEmbedding_algebraMap] using h

theorem datumField_finiteDimensional (O : Subring K) [Algebra.IsAlgebraic O K] (x : K) :
    FiniteDimensional (FractionRing O) (datumField O x) := by
  let : IsScalarTower O (FractionRing O) K := IsScalarTower.of_algebraMap_eq
    (fun a => (coefficientFractionEmbedding_algebraMap O a).symm)
  have hx : IsAlgebraic (FractionRing O) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := O) x).extendScalars
      (IsFractionRing.injective O (FractionRing O))
  exact IntermediateField.adjoin.finiteDimensional hx.isIntegral

theorem datumField_algebraic (O : Subring K) [Algebra.IsAlgebraic O K] (x : K) :
    Algebra.IsAlgebraic (datumField O x) K := by
  let : IsScalarTower O (FractionRing O) K := IsScalarTower.of_algebraMap_eq
    (fun a => (coefficientFractionEmbedding_algebraMap O a).symm)
  let : Algebra.IsAlgebraic (FractionRing O) K := Algebra.IsAlgebraic.extendScalars
    (IsFractionRing.injective O (FractionRing O))
  exact Algebra.IsAlgebraic.tower_top (K := FractionRing O) (datumField O x)

/-- The specified valuation has a discrete restriction to the finite simple
coefficient enlargement, without a separability assumption. -/
theorem datumRestriction_isDiscreteValuationRing
    (O : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (V : ValuationSubring K) (hOV : O ≤ V.toSubring)
    (π : O) (hπ : Irreducible π) (hπV : (π : K) ∈ V.nonunits) (x : K) :
    IsDiscreteValuationRing (V.comap (datumField O x).toSubfield.subtype) := by
  let E := datumField O x
  let W := V.comap E.toSubfield.subtype
  let : FiniteDimensional (FractionRing O) E := datumField_finiteDimensional O x
  obtain ⟨v, hnorm, hring, _⟩ :=
    exists_normalized_realValuation_of_valuationSubring O V hOV π hπ hπV
  let vE := v.comap E.toSubfield.subtype
  have hvalRing : vE.valuationSubring = W := by
    ext a
    exact hring (a : K)
  have hequiv : vE.IsEquiv W.valuation := by
    rw [← hvalRing]
    exact Valuation.isEquiv_valuation_valuationSubring vE
  let p : E := ⟨π, coefficient_le_datumField O x π.2⟩
  have hp0 : p ≠ 0 := by
    intro h
    apply hπ.ne_zero
    apply Subtype.ext
    exact congrArg (fun y : E => (y : K)) h
  have hpW : p ∈ W.nonunits := by
    rw [ValuationAlgebra.mem_nonunits_comap]
    exact hπV
  let : IsFractionRing V.toSubring K := inferInstanceAs (IsFractionRing V K)
  let : Ring.KrullDimLE 1 V := embedded_dimensionLE_one_of_algebraic_dvr O V.toSubring hOV
  have hVtop : V ≠ ⊤ := by
    intro ht
    have hp := V.mem_nonunits_iff.mp hπV
    have hu : IsUnit (⟨(π : K), by simp⟩ : (⊤ : ValuationSubring K)) :=
      (isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr hπ.ne_zero)).map
        (Subring.topEquiv : (⊤ : Subring K) ≃+* K).symm.toRingHom
    rw [ht] at hp
    exact hp.ne ((ValuationSubring.valuation_eq_one_iff ⊤ _).mp hu)
  let : V.valuation.RankOne := (valuationSubring_nonempty_rankOne V hVtop).some
  let : W.valuation.RankOne :=
    (rankOne_comap_of_nonzero_nonunit V E.toSubfield.subtype p hp0 hπV).some
  let : Ring.KrullDimLE 1 W := krullDimLE_one_of_rankOne W
  refine isDiscreteValuationRing_of_finite_extension_normalized O (FractionRing O) E W vE hequiv
    (fun a => ?_) π hπ ?_
  · change v (coefficientFractionEmbedding O (algebraMap O (FractionRing O) a)) ≤ 1
    rw [coefficientFractionEmbedding_algebraMap]
    exact (hring (a : K)).mpr (hOV a.2)
  · change realValuationOrder v
      (coefficientFractionEmbedding O (algebraMap O (FractionRing O) π)) = 1
    simpa only [coefficientFractionEmbedding_algebraMap] using hnorm

/-- The enlarged coefficient DVR as a literal subring of the original field. -/
abbrev datumRing (O : Subring K) (V : ValuationSubring K) (x : K) : Subring K :=
  V.toSubring ⊓ (datumField O x).toSubfield.toSubring

/-- Restriction and embedded intersection give the same actual elements. -/
def datumRestrictionEquiv (O : Subring K) (V : ValuationSubring K) (x : K) :
    (V.comap (datumField O x).toSubfield.subtype) ≃+* datumRing O V x where
  toFun y := ⟨y.1.1, y.2, y.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem datumRing_isDiscreteValuationRing
    (O : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (V : ValuationSubring K) (hOV : O ≤ V.toSubring)
    (π : O) (hπ : Irreducible π) (hπV : (π : K) ∈ V.nonunits) (x : K) :
    IsDiscreteValuationRing (datumRing O V x) := by
  let := datumRestriction_isDiscreteValuationRing O V hOV π hπ hπV x
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (datumRestrictionEquiv O V x)

theorem coefficient_le_datumRing (O : Subring K) (V : ValuationSubring K)
    (hOV : O ≤ V.toSubring) (x : K) : O ≤ datumRing O V x :=
  le_inf hOV (coefficient_le_datumField O x)

theorem datumRing_algebraic (O : Subring K) [Algebra.IsAlgebraic O K]
    (V : ValuationSubring K) (hOV : O ≤ V.toSubring) (x : K) :
    Algebra.IsAlgebraic (datumRing O V x) K := by
  let hOC := coefficient_le_datumRing O V hOV x
  let : Algebra O (datumRing O V x) := (Subring.inclusion hOC).toAlgebra
  let : IsScalarTower O (datumRing O V x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.extendScalars (Subring.inclusion_injective hOC)

/-- A nonunit in the enlarged intersection is still a nonunit at the original
place, because its field inverse remains in the enlarged coefficient field. -/
theorem datumRing_nonunit_mem_original_nonunits
    (O : Subring K) (V : ValuationSubring K) (x : K)
    (r : datumRing O V x) (hr : ¬ IsUnit r) : (r : K) ∈ V.nonunits := by
  apply V.mem_nonunits_iff.mpr
  apply lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr r.2.1)
  intro hv
  have hr0 : (r : K) ≠ 0 := V.valuation.ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hi : (r : K)⁻¹ ∈ datumRing O V x := by
    constructor
    · apply (V.valuation_le_one_iff _).mp
      rw [map_inv₀, hv, inv_one]
    · exact (datumField O x).toSubfield.inv_mem r.2.2
  exact hr (isUnit_iff_exists_inv.mpr
    ⟨⟨(r : K)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hr0)⟩)

/-- GALL's datum enlargement, with an actual uniformizer and a normalized
valuation of the original ambient field retaining exactly the original place. -/
theorem exists_normalized_enlarged_datum
    (O : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (V : ValuationSubring K) (hOV : O ≤ V.toSubring)
    (π : O) (hπ : Irreducible π) (hπV : (π : K) ∈ V.nonunits) (x : K) :
    IsDiscreteValuationRing (datumRing O V x) ∧
      Algebra.IsAlgebraic (datumRing O V x) K ∧
      Algebra.IsAlgebraic (datumField O x) K ∧
      FiniteDimensional (FractionRing O) (datumField O x) ∧
      x ∈ datumField O x ∧
      ∃ r : datumRing O V x, Irreducible r ∧ (r : K) ∈ V.nonunits ∧
        ∃ w : Valuation K ℝ≥0, realValuationOrder w (r : K) = 1 ∧
          (∀ z : K, w z ≤ 1 ↔ z ∈ V) ∧
          ∀ z : K, z ≠ 0 → (0 < realValuationOrder w z ↔ z ∈ V.nonunits) := by
  let := datumRing_isDiscreteValuationRing O V hOV π hπ hπV x
  let := datumRing_algebraic O V hOV x
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible (datumRing O V x)
  have hrV := datumRing_nonunit_mem_original_nonunits O V x r hr.not_isUnit
  obtain ⟨w, hw, hring, hcenter⟩ := exists_normalized_realValuation_of_valuationSubring
    (datumRing O V x) V inf_le_left r hr hrV
  exact ⟨inferInstance, inferInstance, datumField_algebraic O x, datumField_finiteDimensional O x,
    datumField_mem O x, r, hr, hrV, w, hw, hring, hcenter⟩

end HereditaryAtomicity.DVRBase
