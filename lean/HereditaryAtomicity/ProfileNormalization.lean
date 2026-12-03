import HereditaryAtomicity.BranchProfiles

/-! Changing the positive anchor of actual normalized branch profiles. -/

noncomputable section
namespace HereditaryAtomicity

variable {K : Type*} [Field K]
    (B : Subring K) [IsFractionRing B K] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (t : B) (ht0 : t ≠ 0) (htJ : t ∈ Ideal.jacobson (⊥ : Ideal B))
    (u : B) (hu0 : u ≠ 0) (huJ : u ∈ Ideal.jacobson (⊥ : Ideal B))

/-- Normalizing at a second positive anchor divides by its first profile. -/
theorem branchProfile_change_anchor (x : K) (P : MaximalSpectrum B) :
    branchProfile B hB hfield u hu0 huJ x P =
      branchProfile B hB hfield t ht0 htJ x P /
        branchProfile B hB hfield t ht0 htJ u P := by
  rw [branchProfile_eq_order_div, branchProfile_eq_order_div,
    branchProfile_eq_order_div]
  have ht := pruefer_jacobson_real_order_pos B hB hfield ht0 htJ P
  have hu := pruefer_jacobson_real_order_pos B hB hfield hu0 huJ P
  field_simp

/-- One positive uniform sup floor remains positive after changing the anchor.
The element set is arbitrary; no finiteness or factorization input is needed. -/
theorem branchProfile_positive_sup_floor_change_anchor (X : Set K)
    (hfloor : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∃ P : MaximalSpectrum B,
      ε ≤ branchProfile B hB hfield t ht0 htJ x P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∃ P : MaximalSpectrum B,
      ε ≤ branchProfile B hB hfield u hu0 huJ x P := by
  obtain ⟨ε, hε, hf⟩ := hfloor
  obtain ⟨_, Pmax, hmax⟩ := branchProfile_exists_extrema B hB hfield t ht0 htJ
    (Subtype.coe_ne_coe.mpr hu0)
  let b := branchProfile B hB hfield t ht0 htJ u Pmax
  have hb : 0 < b := branchProfile_pos_of_jacobson B hB hfield t ht0 htJ hu0 huJ Pmax
  refine ⟨ε / b, div_pos hε hb, ?_⟩
  intro x hx
  obtain ⟨P, hP⟩ := hf x hx
  refine ⟨P, ?_⟩
  rw [branchProfile_change_anchor B hB hfield t ht0 htJ u hu0 huJ]
  have hpu := branchProfile_pos_of_jacobson B hB hfield t ht0 htJ hu0 huJ P
  exact (div_le_div_of_nonneg_left hε.le hpu (hmax P).2).trans
    ((div_le_div_iff_of_pos_right hpu).mpr hP)

/-- Positivity of the sup floor is independent of the chosen nonzero Jacobson
anchor, including on infinite branch spaces. -/
theorem branchProfile_positive_sup_floor_iff_change_anchor (X : Set K) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∃ P : MaximalSpectrum B,
      ε ≤ branchProfile B hB hfield t ht0 htJ x P) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∃ P : MaximalSpectrum B,
      ε ≤ branchProfile B hB hfield u hu0 huJ x P) :=
  ⟨branchProfile_positive_sup_floor_change_anchor B hB hfield t ht0 htJ u hu0 huJ X,
    branchProfile_positive_sup_floor_change_anchor B hB hfield u hu0 huJ t ht0 htJ X⟩

end HereditaryAtomicity
