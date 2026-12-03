import HereditaryAtomicity.ValuationRank
import HereditaryAtomicity.SparseProductCut
import HereditaryAtomicity.DVRBase.BaseValues
import HereditaryAtomicity.DVRBase.FiniteExtensionOrders
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# Discreteness from finite real order intervals

The finite canonical interval criterion is adapted from VTI/DiscreteValuation.lean.
The real-order bridge preserves the specified actual valuation ring.
-/

namespace HereditaryAtomicity.DVRBase

open scoped NNReal

/-- A finite nondegenerate interval rules out density in an archimedean group. -/
theorem isCyclic_of_finite_value_Ioo
    {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [MulArchimedean G] [Nontrivial G] {a b : G}
    (hab : a < b) (hf : (Set.Ioo a b).Finite) : IsCyclic G := by
  apply LinearOrderedCommGroup.isCyclic_iff_not_denselyOrdered.mpr
  intro hd
  let : DenselyOrdered G := hd
  exact (Set.Ioo_infinite hab) hf

/-- A proper rank-at-most-one valuation ring with a finite nondegenerate
canonical value interval is a DVR. -/
theorem isDiscreteValuationRing_of_finite_value_interval
    {K : Type*} [Field K] (V : ValuationSubring K) [Ring.KrullDimLE 1 V]
    (hV : V ≠ ⊤) {a : V.ValueGroup} (ha0 : 0 < a) (ha1 : a < 1)
    (hf : (Set.Ioo a 1).Finite) : IsDiscreteValuationRing V := by
  let : V.valuation.IsNontrivial := by
    by_contra hn
    exact hV (V.eq_top_iff.mpr hn)
  let : MulArchimedean V.ValueGroup := valuationSubring_valueGroup_mulArchimedean V
  let u : V.ValueGroupˣ := Units.mk0 a (ne_of_gt ha0)
  have hu : u < 1 := ha1
  let : Nontrivial V.ValueGroupˣ := ⟨⟨u, 1, ne_of_lt hu⟩⟩
  have hf' : (Set.Ioo u (1 : V.ValueGroupˣ)).Finite :=
    hf.preimage Units.val_injective.injOn
  let : IsCyclic V.ValueGroupˣ := isCyclic_of_finite_value_Ioo hu hf'
  let : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass V.valuation)) := inferInstance
  let : IsDiscreteValuationRing V.valuation.valuationSubring := inferInstance
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (RingEquiv.subringCongr V.integer_valuation)

/-- Finiteness of the actual additive orders in `[0,1]` gives finiteness of
the canonical value interval below a normalized element. -/
theorem finite_value_interval_of_finite_real_orders
    {K : Type*} [Field K] (V : ValuationSubring K) (v : Valuation K ℝ≥0)
    (hv : v.IsEquiv V.valuation) (p : K) (hp0 : p ≠ 0)
    (hp : realValuationOrder v p = 1)
    (hf : {r : ℝ | ∃ a : K, a ≠ 0 ∧ realValuationOrder v a = r ∧
      0 ≤ r ∧ r ≤ 1}.Finite) : (Set.Ioo (V.valuation p) 1).Finite := by
  classical
  choose a ha using V.valuation_surjective
  let f : V.ValueGroup → ℝ := fun γ => realValuationOrder v (a γ)
  have h0 (γ : V.ValueGroup) (hγ : γ ∈ Set.Ioo (V.valuation p) 1) : a γ ≠ 0 := by
    apply V.valuation.ne_zero_iff.mp
    rw [ha]
    exact ne_of_gt ((pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hp0)).trans hγ.1)
  have hinj : Set.InjOn f (Set.Ioo (V.valuation p) 1) := by
    intro γ hγ δ hδ heq
    apply le_antisymm
    · rw [← ha γ, ← ha δ]
      apply (hv (a γ) (a δ)).mp
      apply (realValuationOrder_le_iff v (h0 δ hδ) (h0 γ hγ)).mp
      exact heq.ge
    · rw [← ha γ, ← ha δ]
      apply (hv (a δ) (a γ)).mp
      apply (realValuationOrder_le_iff v (h0 γ hγ) (h0 δ hδ)).mp
      exact heq.le
  apply Set.Finite.of_finite_image (s := Set.Ioo (V.valuation p) 1) (f := f) ?_ hinj
  apply hf.subset
  rintro r ⟨γ, hγ, rfl⟩
  refine ⟨a γ, h0 γ hγ, rfl, ?_, ?_⟩
  · apply (realValuationOrder_nonneg_iff v (h0 γ hγ)).mpr
    have h := (hv (a γ) 1).mpr (by simpa only [ha, map_one] using hγ.2.le)
    simpa only [map_one] using h
  · rw [← hp]
    apply (realValuationOrder_le_iff v (h0 γ hγ) hp0).mpr
    exact (hv p (a γ)).mpr (by simpa only [ha] using hγ.1.le)

/-- A finite extension of a normalized DVR coefficient fraction field has
an actual discrete restriction at every specified proper rank-one place.
No separability or finite-normalization hypothesis is needed. -/
theorem isDiscreteValuationRing_of_finite_extension_normalized
    (O k E : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field k] [Field E] [Algebra O k] [IsFractionRing O k]
    [Algebra k E] [FiniteDimensional k E]
    (V : ValuationSubring E) [Ring.KrullDimLE 1 V]
    (v : Valuation E ℝ≥0) (hv : v.IsEquiv V.valuation)
    (hb : ∀ a : O, v (algebraMap k E (algebraMap O k a)) ≤ 1)
    (π : O) (hπ : Irreducible π)
    (hnorm : realValuationOrder v (algebraMap k E (algebraMap O k π)) = 1) :
    IsDiscreteValuationRing V := by
  let p : E := algebraMap k E (algebraMap O k π)
  have hp0 : p ≠ 0 := by
    simpa only [p, map_zero] using (algebraMap k E).injective.ne
      ((IsFractionRing.injective O k).ne hπ.ne_zero)
  have hp1 : V.valuation p < 1 := by
    have h : v p < v 1 := by
      rw [map_one]
      exact (realValuationOrder_pos_iff v hp0).mp (by rw [hnorm]; exact zero_lt_one)
    simpa only [map_one] using (hv.lt_iff_lt (x := p) (y := 1)).mp h
  have hVp0 := V.valuation.ne_zero_iff.mpr hp0
  have hV : V ≠ ⊤ := by
    intro htop
    exact (V.eq_top_iff.mp htop) ⟨p, hVp0, hp1.ne⟩
  apply isDiscreteValuationRing_of_finite_value_interval V hV
    (pos_iff_ne_zero.mpr hVp0) hp1
  apply finite_value_interval_of_finite_real_orders V v hv p hp0 hnorm
  apply finite_real_orders_unit_interval_of_finiteDimensional k E v
  intro a ha
  exact normalized_base_fraction_order_integral O k E (algebraMap k E) v hb hπ hnorm ha

end HereditaryAtomicity.DVRBase
