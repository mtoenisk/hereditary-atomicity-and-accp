import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace HereditaryAtomicity.AffinePerfection

/-- A subalgebra containing rational expressions for a primitive generator and its
coefficient field has the full extension as its fraction field. -/
theorem isFractionRing_of_adjoin_primitive {F E : Type*} [Field F] [Field E] [Algebra F E]
    (B : Subalgebra F E) (C : IntermediateField F E) (a : E)
    (hprim : IntermediateField.adjoin C {a} = ⊤)
    (hC : ∀ c : C, (c : E) ∈ IntermediateField.adjoin F (B : Set E))
    (ha : a ∈ IntermediateField.adjoin F (B : Set E)) : IsFractionRing B E := by
  let D := IntermediateField.adjoin F (B : Set E)
  have hCD : C ≤ D := fun x hx ↦ hC ⟨x, hx⟩
  have hall : (⊤ : IntermediateField C E) ≤ IntermediateField.extendScalars hCD := by
    rw [← hprim]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha)
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ D := hall (IntermediateField.mem_top)
  obtain ⟨u, hu, v, hv, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_eq B] at hu hv
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, he⟩

end HereditaryAtomicity.AffinePerfection
