import HereditaryAtomicity.CompactRankOneBezout
import HereditaryAtomicity.DVRBase.CoefficientRestriction
import HereditaryAtomicity.DVRBase.CoefficientRestrictionCompact

/-!
# Bézout coefficient restriction (RES)

A nonzero common Jacobson coefficient in a one-dimensional Prüfer domain
produces a one-dimensional Bézout restriction with the full coefficient
fraction field. The proof uses the actual patch-compact family of restricted
maximal branches and requires no algebraicity assumption on the field extension.
-/

noncomputable section

namespace HereditaryAtomicity.DVRBase

open scoped ValuationPatch NNReal

variable {L F : Type*} [Field L] [Field F]

/-- RES for the literal coefficient restriction. No algebraicity hypothesis
is needed: a common nonzero Jacobson coefficient keeps all restricted branches
nontrivial and supplies the compact rank-one separator argument. -/
theorem coefficientRestriction_bezout_dimension_one
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (g : L →+* F)
    (x : L) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B)) :
    IsBezout (B.comap g) ∧ Ring.KrullDimLE 1 (B.comap g) ∧
      ringKrullDim (B.comap g) = 1 ∧ IsFractionRing (B.comap g) L := by
  let C := B.comap g
  let : IsFractionRing C L := isFractionRing_coefficientRestriction B g x hx0 hxB hxJ
  have hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥ := by
    intro he
    have hx := hxJ
    rw [he, Ideal.mem_bot] at hx
    have hzero := congrArg Subtype.val hx
    change g x = 0 at hzero
    exact hx0 (g.injective (hzero.trans (map_zero g).symm))
  have hfield : ¬ IsField B := by
    intro hf
    exact hJ (le_antisymm (sInf_le ⟨le_rfl, Ring.isField_iff_maximal_bot.mp hf⟩) bot_le)
  let family : MaximalSpectrum B → ValuationSubring L :=
    fun P => (prueferMaximalValuation B hB P).comap g
  let X := Set.range family
  have hX : IsCompact X :=
    isCompact_range_restricted_prueferMaximalValuation B hB hfield hJ g
  have hne : X.Nonempty := Set.range_nonempty family
  have hC : ∀ z : L, z ∈ C ↔ ∀ V ∈ X, z ∈ V := by
    intro z
    change g z ∈ B ↔ _
    rw [mem_pruefer_iff_mem_all_maximalValuations B hB]
    constructor
    · intro hz V hV
      obtain ⟨P, rfl⟩ := hV
      exact hz P
    · intro hz P
      exact hz (family P) ⟨P, rfl⟩
  have hrank : ∀ V ∈ X, Nonempty V.valuation.RankOne := by
    rintro V ⟨P, rfl⟩
    exact rankOne_restricted_prueferMaximalValuation B hB hfield g x hx0 hxB hxJ P
  have hxsmall : ∀ V ∈ X, V.valuation x < 1 := by
    rintro V ⟨P, rfl⟩
    exact (family P).mem_nonunits_iff.mp
      (coefficient_mem_restricted_prueferMaximalValuation_nonunits B hB g x hxB hxJ P)
  let : IsBezout C := isBezout_of_compact_rankOne_intersection hX hne hrank hx0 hxsmall C hC
  let : Ring.KrullDimLE 1 C := krullDimLE_one_of_compact_bezout_intersection hX hne
    (fun V hV => by
      let := (hrank V hV).some
      exact krullDimLE_one_of_rankOne V) C hC
  have hJC : Ideal.jacobson (⊥ : Ideal C) ≠ ⊥ :=
    jacobson_coefficientRestriction_ne_bot B g x hx0 hxB hxJ
  have hfieldC : ¬ IsField C := by
    intro hf
    exact hJC (le_antisymm (sInf_le ⟨le_rfl, Ring.isField_iff_maximal_bot.mp hf⟩) bot_le)
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  apply eq_of_le_of_not_lt (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 C))
  intro hlt
  have hz : ringKrullDim C ≤ 0 := Order.le_of_lt_succ hlt
  let : Ring.KrullDimLE 0 C := Ring.krullDimLE_iff.mpr hz
  exact hfieldC Ring.KrullDimLE.isField_of_isDomain

/-- IC over the original Prüfer ring with both target restriction hypotheses
discharged by RES. The conclusion retains the original valuation and ideal. -/
theorem exists_coefficient_anchor_pruefer_of_jacobson
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (g : L →+* F) (P₀ : MaximalSpectrum B) (v : Valuation F ℝ≥0)
    (hv : v.valuationSubring = prueferMaximalValuation B hB P₀)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (m : ℕ) (hm : 0 < m)
    (hr : realValuationOrder v (g r) = 1)
    (hx : realValuationOrder v (g x) = m) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder v (g π) = 1 ∧ g (π ^ m / x) ∈ B := by
  let := (coefficientRestriction_bezout_dimension_one B hB g x hx0 hxB hxJ).1
  exact exists_coefficient_anchor_pruefer_of_bezout B hB hfield g P₀ v hv r x hr0 hx0
    hxB hxJ m hm hr hx

end HereditaryAtomicity.DVRBase
