import HereditaryAtomicity.BranchProfiles
import HereditaryAtomicity.CompactPoleCombination
import HereditaryAtomicity.ValuationPatch
import HereditaryAtomicity.ValuationAlgebra.GaloisOrbit

/-!
# Compact actual restricted maximal-valuation families

The maximal spectrum's compactness and clopen fraction-membership loci yield
continuity into the patch valuation space. Restriction to the coefficient field
then preserves compactness, with the actual source branches retained.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal ValuationPatch
variable {L F : Type*} [Field L] [Field F]

/-- Actual maximal localization branches vary continuously in the patch
valuation topology when the one-dimensional Prüfer source has nonzero Jacobson radical. -/
theorem continuous_prueferMaximalValuation_patch
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥) :
    Continuous (prueferMaximalValuation B hB) := by
  apply ValuationPatch.isEmbedding_membership.continuous_iff.mpr
  apply continuous_pi
  intro x
  apply (continuous_bool_rng true).mpr
  simpa only [Set.preimage, Set.mem_singleton_iff, Function.comp_def,
    ValuationPatch.membership_eq_true] using
      isClopen_mem_prueferMaximalValuation B hB hfield hJ x

/-- The actual full maximal-branch family is patch compact. -/
theorem isCompact_range_prueferMaximalValuation
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥) :
    IsCompact (Set.range (prueferMaximalValuation B hB)) := by
  let := compactSpace_maximalSpectrum_of_nonzero_jacobson hJ
  exact isCompact_range (continuous_prueferMaximalValuation_patch B hB hfield hJ)

/-- Restricting every actual source branch to a specified coefficient field
gives a patch-compact family of actual valuation subrings of that field. -/
theorem isCompact_range_restricted_prueferMaximalValuation
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥) (g : L →+* F) :
    IsCompact (Set.range fun P : MaximalSpectrum B =>
      (prueferMaximalValuation B hB P).comap g) := by
  let := compactSpace_maximalSpectrum_of_nonzero_jacobson hJ
  exact isCompact_range ((ValuationPatch.continuous_comap g).comp
    (continuous_prueferMaximalValuation_patch B hB hfield hJ))

/-- The restricted family intersects to exactly the actual coefficient
restriction, rather than an abstract isomorphic copy. -/
theorem coefficientRestriction_eq_iInf_restricted_prueferMaximalValuation
    (B : Subring F) [IsFractionRing B F] (hB : IsPrueferDomain B) (g : L →+* F) :
    B.comap g = ⨅ P : MaximalSpectrum B,
      ((prueferMaximalValuation B hB P).comap g).toSubring := by
  ext x
  change g x ∈ B ↔ _
  rw [mem_pruefer_iff_mem_all_maximalValuations B hB, Subring.mem_iInf]
  rfl

/-- Restricting a rank-one valuation ring preserves rank one whenever a
specified nonzero coefficient remains in its maximal ideal. -/
theorem rankOne_comap_of_nonzero_nonunit
    (W : ValuationSubring F) [W.valuation.RankOne] (g : L →+* F)
    (x : L) (hx0 : x ≠ 0) (hx : g x ∈ W.nonunits) :
    Nonempty (W.comap g).valuation.RankOne := by
  let v := ValuationApproximation.realValuation W.valuation
  have hv : v.IsEquiv W.valuation := ValuationApproximation.realValuation_isEquiv _
  let vL := v.comap g
  have hvalRing : vL.valuationSubring = W.comap g := by
    ext a
    change v (g a) ≤ 1 ↔ g a ∈ W
    rw [← W.valuation_le_one_iff]
    simpa only [map_one] using hv (g a) 1
  have hvx : vL x < 1 := by
    have h := hv.lt_iff_lt (x := g x) (y := (1 : F))
    simpa only [vL, Valuation.comap_apply, map_one] using h.mpr (W.mem_nonunits_iff.mp hx)
  have hvL : vL.IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one vL).mpr ⟨x, hx0, hvx⟩
  have he : (W.comap g).valuation.IsEquiv vL := by
    rw [← hvalRing]
    exact (Valuation.isEquiv_valuation_valuationSubring vL).symm
  let : (W.comap g).valuation.IsNontrivial := he.isNontrivial_iff.mpr hvL
  let : MulArchimedean (MonoidWithZeroHom.ValueGroup₀ (.ofClass vL)) :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
  exact MulArchimedean.comap he.orderMonoidIso.toMonoidHom he.orderMonoidIso.strictMono

/-- Every restricted actual maximal branch has rank one when a nonzero
coefficient lies in the source Jacobson radical. -/
theorem rankOne_restricted_prueferMaximalValuation
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B) (g : L →+* F)
    (x : L) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (P : MaximalSpectrum B) :
    Nonempty ((prueferMaximalValuation B hB P).comap g).valuation.RankOne := by
  let := (prueferMaximalValuation_rankOne B hB hfield P).some
  apply rankOne_comap_of_nonzero_nonunit _ g x hx0
  apply (prueferMaximalValuation B hB P).mem_nonunits_iff.mpr
  exact (prueferMaximalValuation_lt_one_iff B hB P ⟨g x, hxB⟩).mpr
    ((show Ideal.jacobson (⊥ : Ideal B) ≤ P.asIdeal from
      sInf_le ⟨bot_le, P.isMaximal⟩) hxJ)

/-- A common Jacobson coefficient lies in every restricted branch's actual
maximal ideal, with no choice of normalized real valuation in the statement. -/
theorem coefficient_mem_restricted_prueferMaximalValuation_nonunits
    (B : Subring F) [IsFractionRing B F] (hB : IsPrueferDomain B)
    (g : L →+* F) (x : L) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (P : MaximalSpectrum B) :
    x ∈ ((prueferMaximalValuation B hB P).comap g).nonunits := by
  rw [ValuationAlgebra.mem_nonunits_comap]
  apply (prueferMaximalValuation B hB P).mem_nonunits_iff.mpr
  exact (prueferMaximalValuation_lt_one_iff B hB P ⟨g x, hxB⟩).mpr
    ((show Ideal.jacobson (⊥ : Ideal B) ≤ P.asIdeal from
      sInf_le ⟨bot_le, P.isMaximal⟩) hxJ)

/-- A rank-one valuation ring has Krull dimension at most one. -/
theorem krullDimLE_one_of_rankOne
    (V : ValuationSubring F) [V.valuation.RankOne] : Ring.KrullDimLE 1 V := by
  apply Ring.KrullDimLE.mk₁'
  intro P hP0 hP
  obtain ⟨b, hbP, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hbF : (b : F) ≠ 0 := fun h => hb0 (Subtype.ext h)
  have hEq : P = IsLocalRing.maximalIdeal V := by
    apply le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top)
    intro a ha
    by_cases ha0 : a = 0
    · simpa only [ha0] using P.zero_mem
    have haF : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hva : V.valuation (a : F) < 1 :=
      V.mem_nonunits_iff.mp (V.coe_mem_nonunits_iff.mpr ha)
    have hposa : 0 < V.valuation (a : F) :=
      pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr haF)
    have hposb : 0 < V.valuation (b : F) :=
      pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hbF)
    have hpole : 1 < V.valuation ((a : F)⁻¹) := by
      rw [map_inv₀]
      exact (one_lt_inv₀ hposa).mpr hva
    obtain ⟨n, hn⟩ := exists_valuation_lt_pow_of_rankOne V hpole ((b : F)⁻¹)
    have hval : V.valuation ((a : F)^n) ≤ V.valuation (b : F) := by
      rw [inv_pow, map_inv₀, map_inv₀] at hn
      exact ((inv_lt_inv₀ hposb (by simpa only [map_pow] using pow_pos hposa n)).mp hn).le
    obtain ⟨c, hc⟩ := (V.valuation_le_iff _ _).mp hval
    apply hP.mem_of_pow_mem n
    have hmul : c * b = a ^ n := by
      apply Subtype.ext
      change (c : F) * (b : F) = (a : F) ^ n
      exact hc
    rw [← hmul]
    exact P.mul_mem_left c hbP
  rw [hEq]
  infer_instance

end HereditaryAtomicity.DVRBase
