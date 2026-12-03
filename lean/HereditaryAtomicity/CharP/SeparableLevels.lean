import HereditaryAtomicity.CharP.FrobeniusAmbient

/-!
# Separability from a Frobenius coordinate

The finite-extension criterion E = K(E^p) implies E/K is separable. Its proof
uses the actual separable closure and minimality of its purely inseparable
exponent. Combined with the independently constructed Frobenius basis, this
shows that every non-pth-power coordinate separates a one-variable function
field over perfect constants.
-/

namespace HereditaryAtomicity.CharP

open IntermediateField

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
    (p : ℕ) [ExpChar E p]

/-- The elementary Frobenius criterion for a finite field extension to be separable. -/
theorem isSeparable_of_adjoin_pthPowers_eq_top [FiniteDimensional K E]
    (hgen : IntermediateField.adjoin K (pthPowers E p : Set E) = ⊤) :
    Algebra.IsSeparable K E := by
  let S := separableClosure K E
  have : IsPurelyInseparable S E := separableClosure.isPurelyInseparable K E
  have he : IsPurelyInseparable.exponent S E = 0 := by
    by_contra he
    let e := IsPurelyInseparable.exponent S E
    have hpos : 0 < e := Nat.pos_of_ne_zero he
    let T : Subfield E := S.toSubfield.comap (iterateFrobenius E p (e - 1))
    have hKT : Set.range (algebraMap K E) ⊆ T := by
      rintro _ ⟨a, rfl⟩
      change (algebraMap K E a) ^ p ^ (e - 1) ∈ S
      exact pow_mem (S.algebraMap_mem a) (p ^ (e - 1))
    have hPT : (pthPowers E p : Set E) ⊆ T := by
      intro x hx
      rcases (mem_pthPowers E p x).mp hx with ⟨y, rfl⟩
      change (y ^ p) ^ p ^ (e - 1) ∈ S
      have hy := IsPurelyInseparable.exponent_def' S p y
      have hpow : p * p ^ (e - 1) = p ^ e := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [← pow_mul, hpow]
      obtain ⟨z, hz⟩ := hy
      exact hz ▸ z.property
    have hT : ∀ x : E, x ∈ T := by
      intro x
      have hx : x ∈ IntermediateField.adjoin K (pthPowers E p : Set E) := by rw [hgen]; trivial
      exact (IntermediateField.adjoin_le_subfield (F := K) (S := (pthPowers E p : Set E)) hKT hPT) hx
    obtain ⟨x, hx⟩ := IsPurelyInseparable.exponent_min' (K := S) (L := E) p
      (Nat.sub_lt hpos (by decide : 0 < 1))
    exact hx ⟨⟨_, hT x⟩, rfl⟩
  rw [← separableClosure.eq_top_iff]
  apply top_unique
  intro x _
  have hx := IsPurelyInseparable.exponent_def' S p x
  obtain ⟨z, hz⟩ := hx
  have hz' : (z : E) = x := by simpa [he] using hz
  exact hz' ▸ z.property

/-- A Frobenius coordinate lying in the base field makes a finite extension separable. -/
theorem isSeparable_of_frobeniusCoordinate [FiniteDimensional K E] {x : E}
    (hx : x ∈ (algebraMap K E).range)
    (hgen : IntermediateField.adjoin (pthPowers E p) {x} = ⊤) :
    Algebra.IsSeparable K E := by
  apply isSeparable_of_adjoin_pthPowers_eq_top K E p
  let T := IntermediateField.adjoin K (pthPowers E p : Set E)
  have hsub : (IntermediateField.adjoin (pthPowers E p) {x}).toSubfield ≤ T.toSubfield := by
    refine IntermediateField.adjoin_le_subfield (F := pthPowers E p) (S := {x}) ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact IntermediateField.subset_adjoin K _ a.property
    · rintro y (rfl : y = x)
      obtain ⟨a, rfl⟩ := hx
      exact T.algebraMap_mem a
  apply top_unique
  intro y _
  apply hsub
  rw [hgen]
  trivial

/-- Every non-pth-power coordinate separates a one-variable function field over perfect constants. -/
theorem finiteFunctionField_isSeparable_of_not_mem (k F : Type*) [Field k] [Field F]
    [Algebra k F] [ExpChar k p] [ExpChar F p] [PerfectField k]
    [Algebra.EssFiniteType k F] (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p) :
    Algebra.IsSeparable (IntermediateField.adjoin k {t}) F := by
  have htrans := transcendental_of_not_mem_pthPowers k ht
  have := FunctionField.isAlgebraic_adjoin_of_trdeg_one k F htr t htrans
  have := Algebra.EssFiniteType.of_comp k (IntermediateField.adjoin k {t}) F
  have : FiniteDimensional (IntermediateField.adjoin k {t}) F :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hgen := (finiteFunctionField_frobeniusBasis k hp htr ht).1
  apply isSeparable_of_frobeniusCoordinate (IntermediateField.adjoin k {t}) F p _ hgen
  exact ⟨⟨t, IntermediateField.subset_adjoin k {t} (Set.mem_singleton t)⟩, rfl⟩

variable (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar k p] [ExpChar F p] [PerfectField k]

/-- The specified coordinate viewed in an actual intermediate level. -/
def levelCoordinate (t : F) (L : IntermediateField (IntermediateField.adjoin k {t}) F) : L :=
  algebraMap (IntermediateField.adjoin k {t}) L
    ⟨t, IntermediateField.subset_adjoin k {t} (Set.mem_singleton t)⟩

omit [PerfectField k] in
@[simp] theorem coe_levelCoordinate (t : F)
    (L : IntermediateField (IntermediateField.adjoin k {t}) F) :
    (levelCoordinate k F t L : F) = t := rfl

theorem level_frobeniusBasis (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p)
    (L : IntermediateField (IntermediateField.adjoin k {t}) F) :
    IntermediateField.adjoin (pthPowers L p) {levelCoordinate k F t L} = ⊤ ∧
      Module.finrank (pthPowers L p) L = p := by
  have htL : levelCoordinate k F t L ∉ pthPowers L p :=
    not_mem_pthPowers_of_coe_not_mem p L ht
  have htrL : Algebra.trdeg k L = 1 :=
    trdeg_intermediateField_eq_one k F p htr (L.restrictScalars k)
      (t := levelCoordinate k F t L) ht
  exact (frobeniusBasis_of_trdeg_one k L p hp htrL htL).imp_right And.right

/-- Every actual finite level is separable over the coordinate field. -/
theorem level_isSeparable (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p)
    (L : IntermediateField (IntermediateField.adjoin k {t}) F)
    [FiniteDimensional (IntermediateField.adjoin k {t}) L] :
    Algebra.IsSeparable (IntermediateField.adjoin k {t}) L := by
  apply isSeparable_of_frobeniusCoordinate _ L p _ (level_frobeniusBasis k F p hp htr ht L).1
  exact ⟨⟨t, IntermediateField.subset_adjoin k {t} (Set.mem_singleton t)⟩, rfl⟩

/-- The entire algebraic ambient field is separable over any non-Frobenius coordinate. -/
theorem isSeparable_adjoin_of_trdeg_one (hp : p.Prime) (htr : Algebra.trdeg k F = 1)
    {t : F} (ht : t ∉ pthPowers F p) :
    Algebra.IsSeparable (IntermediateField.adjoin k {t}) F := by
  let K := IntermediateField.adjoin k {t}
  have : Algebra.IsAlgebraic K F := FunctionField.isAlgebraic_adjoin_of_trdeg_one k F htr t
    (transcendental_of_not_mem_pthPowers k ht)
  constructor
  intro x
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K F).mp
    (level_isSeparable k F p hp htr ht (IntermediateField.adjoin K {x}))


end HereditaryAtomicity.CharP
