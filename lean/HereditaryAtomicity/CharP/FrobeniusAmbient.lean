import HereditaryAtomicity.CharP.FrobeniusBasis

/-!
# Frobenius generation in an arbitrary one-variable field

Finite generation of the ambient field is unnecessary for its Frobenius
degree. Each individual element lies in the finite-type subfield generated
by it and the chosen element outside the Frobenius image. The finite-level
generation theorem therefore supplies generation of the entire field.
-/

noncomputable section

namespace HereditaryAtomicity.CharP

/-- A `p`th power in an actual intermediate field remains a `p`th power
after the field's inclusion into the ambient field. -/
theorem pthPowers_mem_of_mem_intermediateField
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar F p] (L : IntermediateField k F)
    {a : L} (ha : a ∈ pthPowers L p) : (a : F) ∈ pthPowers F p := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨(b : F), congrArg (fun z : L => (z : F)) hb⟩

/-- Failure to be an ambient `p`th power persists in every actual
intermediate field containing the element. -/
theorem not_mem_pthPowers_of_coe_not_mem
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar F p] (L : IntermediateField k F)
    {a : L} (ha : (a : F) ∉ pthPowers F p) : a ∉ pthPowers L p :=
  fun h => ha (pthPowers_mem_of_mem_intermediateField p L h)

/-- Every intermediate field containing a specified non-Frobenius element
has transcendence degree one. Neither the ambient nor intermediate field
is assumed finitely generated. -/
theorem trdeg_intermediateField_eq_one
    (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar k p] [ExpChar F p] [PerfectField k]
    (htr : Algebra.trdeg k F = 1) (L : IntermediateField k F)
    {t : L} (ht : (t : F) ∉ pthPowers F p) : Algebra.trdeg k L = 1 := by
  apply le_antisymm
  · simpa only [htr] using trdeg_le_of_injective L.val L.val.injective
  · apply Cardinal.one_le_iff_ne_zero.mpr
    intro hzero
    let : Algebra.IsAlgebraic k L := trdeg_eq_zero_iff.mp hzero
    let : PerfectField L := Algebra.IsAlgebraic.perfectField k
    apply not_mem_pthPowers_of_coe_not_mem p L ht
    exact ⟨(frobeniusEquiv L p).symm t, (frobeniusEquiv L p).apply_symm_apply t⟩

/-- In a transcendence-degree-one field over perfect constants, any element
outside the `p`th powers generates the ambient field over its `p`th-power
subfield. There is no finite-generation assumption on the ambient field. -/
theorem adjoin_pthPowers_eq_top_of_trdeg_one
    (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar k p] [ExpChar F p] [PerfectField k]
    (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p) :
    IntermediateField.adjoin (pthPowers F p) {t} = ⊤ := by
  let T := IntermediateField.adjoin (pthPowers F p) {t}
  apply top_unique
  intro x _
  let L := IntermediateField.adjoin k ({t, x} : Set F)
  let : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
  let tL : L := ⟨t, IntermediateField.subset_adjoin k _ (by simp)⟩
  let xL : L := ⟨x, IntermediateField.subset_adjoin k _ (by simp)⟩
  have htL : tL ∉ pthPowers L p := not_mem_pthPowers_of_coe_not_mem p L ht
  have htrL : Algebra.trdeg k L = 1 :=
    trdeg_intermediateField_eq_one k F p htr L (t := tL) ht
  have hgen := (finiteFunctionField_frobeniusBasis (F := L) (p := p) k hp htrL htL).1
  have hle : (IntermediateField.adjoin (pthPowers L p) {tL}).toSubfield ≤
      T.toSubfield.comap L.val.toRingHom := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      change ((a : L) : F) ∈ T
      have ha : ((a : L) : F) ∈ pthPowers F p :=
        pthPowers_mem_of_mem_intermediateField p L a.property
      exact T.algebraMap_mem ⟨_, ha⟩
    · rintro z rfl
      change t ∈ T
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact hle (show xL ∈ (IntermediateField.adjoin (pthPowers L p) {tL}).toSubfield by
    rw [hgen]
    trivial)

/-- The actual ambient Frobenius extension is finite of degree exactly `p`
once a non-`p`th-power coordinate is specified, even if the ambient function
field is an infinite algebraic extension of a rational function field. -/
theorem frobeniusBasis_of_trdeg_one
    (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar k p] [ExpChar F p] [PerfectField k]
    (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p) :
    IntermediateField.adjoin (pthPowers F p) {t} = ⊤ ∧
      FiniteDimensional (pthPowers F p) F ∧ Module.finrank (pthPowers F p) F = p := by
  have hgen := adjoin_pthPowers_eq_top_of_trdeg_one k F p hp htr ht
  refine ⟨hgen, finiteDimensional_pthPowers_of_adjoin_eq_top hgen, ?_⟩
  rw [← IntermediateField.finrank_top' (F := pthPowers F p) (E := F), ← hgen]
  exact finrank_adjoin_pthPowers_of_not_mem hp ht

end HereditaryAtomicity.CharP
