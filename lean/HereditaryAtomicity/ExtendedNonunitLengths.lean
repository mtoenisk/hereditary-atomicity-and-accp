import HereditaryAtomicity.NonunitLengths
import Mathlib.Data.ENat.Lattice
import Mathlib.Basic.Real.ENatENNReal

/-!
# Extended lengths of all nonunit decompositions

The value is the supremum of the actual natural length set in `ℕ∞`.
No atomicity is assumed. Finite values are attained maxima, and infinity
means precisely the absence of a uniform bound on all nonunit decompositions.
-/

noncomputable section
namespace HereditaryAtomicity

section Monoid
variable {R : Type*} [CommMonoid R] {x y : R}

/-- The actual extended supremum of all intrinsic nonunit decomposition lengths. -/
def extendedNonunitFactorizationLength (x : R) : ℕ∞ :=
  ⨆ n ∈ nonunitFactorizationLengths x, (n : ℕ∞)

/-- Every realized natural length is bounded by the extended length. -/
theorem le_extendedNonunitFactorizationLength {n : ℕ}
    (hn : n ∈ nonunitFactorizationLengths x) :
    (n : ℕ∞) ≤ extendedNonunitFactorizationLength x :=
  le_iSup_of_le n (le_iSup_of_le hn le_rfl)

/-- An actual all-nonunit decomposition contributes its literal cardinality. -/
theorem card_le_extendedNonunitFactorizationLength (s : Multiset R)
    (hnu : ∀ a ∈ s, ¬ IsUnit a) (hfac : Associated s.prod x) :
    (s.card : ℕ∞) ≤ extendedNonunitFactorizationLength x :=
  le_extendedNonunitFactorizationLength ⟨s, hnu, hfac, rfl⟩

/-- Bounds on the extended value are exactly bounds on all realized lengths. -/
theorem extendedNonunitFactorizationLength_le_iff {b : ℕ∞} :
    extendedNonunitFactorizationLength x ≤ b ↔
      ∀ n ∈ nonunitFactorizationLengths x, (n : ℕ∞) ≤ b := by
  simp only [extendedNonunitFactorizationLength, iSup_le_iff]

/-- Associated elements have identical extended lengths. -/
theorem extendedNonunitFactorizationLength_eq_of_associated (hxy : Associated x y) :
    extendedNonunitFactorizationLength x = extendedNonunitFactorizationLength y := by
  simp only [extendedNonunitFactorizationLength,
    nonunitFactorizationLengths_eq_of_associated hxy]

/-- A greatest natural length is the exact finite extended length. -/
theorem IsMaxNonunitFactorizationLength.extended_eq {L : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L) :
    extendedNonunitFactorizationLength x = (L : ℕ∞) := by
  apply le_antisymm
  · exact extendedNonunitFactorizationLength_le_iff.mpr
      (fun n hn => ENat.natCast_le_natCast.mpr (hL.2 hn))
  · exact le_extendedNonunitFactorizationLength hL.1

/-- Finite extended length is exactly boundedness of all nonunit decompositions. -/
theorem extendedNonunitFactorizationLength_ne_top_iff :
    extendedNonunitFactorizationLength x ≠ ⊤ ↔ Factorization.HasBoundedFactorizations x := by
  constructor
  · intro h
    refine ⟨(extendedNonunitFactorizationLength x).toNat, fun s hs hfac => ?_⟩
    simpa using ENat.toNat_le_toNat (card_le_extendedNonunitFactorizationLength s hs hfac) h
  · intro h
    obtain ⟨L, hL⟩ := hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength.mp h
    rw [hL.extended_eq]
    exact ENat.natCast_ne_top L

/-- The infinite case means that no natural bound controls all decompositions. -/
theorem extendedNonunitFactorizationLength_eq_top_iff :
    extendedNonunitFactorizationLength x = ⊤ ↔ ¬ Factorization.HasBoundedFactorizations x := by
  simpa only [not_not] using (extendedNonunitFactorizationLength_ne_top_iff (x := x)).not

/-- Every finite value is attained; no default natural supremum is used. -/
theorem extendedNonunitFactorizationLength_eq_natCast_iff {L : ℕ} :
    extendedNonunitFactorizationLength x = (L : ℕ∞) ↔ IsMaxNonunitFactorizationLength x L := by
  constructor
  · intro h
    have hf : Factorization.HasBoundedFactorizations x :=
      extendedNonunitFactorizationLength_ne_top_iff.mp (h ▸ ENat.natCast_ne_top L)
    obtain ⟨M, hM⟩ := hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength.mp hf
    have hML : M = L := ENat.natCast_inj.mp (hM.extended_eq.symm.trans h)
    exact hML ▸ hM
  · exact IsMaxNonunitFactorizationLength.extended_eq

/-- Units have only the empty nonunit decomposition. -/
theorem extendedNonunitFactorizationLength_eq_zero_of_isUnit (hx : IsUnit x) :
    extendedNonunitFactorizationLength x = 0 := by
  apply le_antisymm _ zero_le
  apply extendedNonunitFactorizationLength_le_iff.mpr
  rintro n ⟨s, hs, hfac, rfl⟩
  have hzero : s = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    exact hs a ha (isUnit_of_dvd_unit (Multiset.dvd_prod ha) (hfac.isUnit_iff.mpr hx))
  simp [hzero]

@[simp] theorem extendedNonunitFactorizationLength_one :
    extendedNonunitFactorizationLength (1 : R) = 0 :=
  extendedNonunitFactorizationLength_eq_zero_of_isUnit isUnit_one

/-- Concatenating actual decompositions adds their lengths. -/
theorem add_mem_nonunitFactorizationLengths {m n : ℕ}
    (hm : m ∈ nonunitFactorizationLengths x) (hn : n ∈ nonunitFactorizationLengths y) :
    m + n ∈ nonunitFactorizationLengths (x * y) := by
  obtain ⟨s, hs, hsx, hsm⟩ := hm
  obtain ⟨t, ht, hty, htn⟩ := hn
  refine ⟨s + t, ?_, ?_, by simp [hsm, htn]⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hs a ha
    · exact ht a ha
  · simpa using hsx.mul_mul hty

/-- Multiplication superadds actual extended lengths, including infinity. -/
theorem extendedNonunitFactorizationLength_mul_le (x y : R) :
    extendedNonunitFactorizationLength x + extendedNonunitFactorizationLength y ≤
      extendedNonunitFactorizationLength (x * y) := by
  apply ENat.biSup_add_biSup_le
    (nonunitFactorizationLengths_nonempty x) (nonunitFactorizationLengths_nonempty y)
  intro m hm n hn
  simpa only [← ENat.natCast_add] using
    le_extendedNonunitFactorizationLength (add_mem_nonunitFactorizationLengths hm hn)

/-- The repeated-factor decomposition gives at least n factors in the nth power. -/
theorem natCast_le_extendedNonunitFactorizationLength_pow
    (hx : ¬ IsUnit x) (n : ℕ) :
    (n : ℕ∞) ≤ extendedNonunitFactorizationLength (x ^ n) := by
  apply le_extendedNonunitFactorizationLength
  refine ⟨Multiset.replicate n x, ?_, ?_, by simp⟩
  · intro a ha
    exact (Multiset.mem_replicate.mp ha).2 ▸ hx
  · simp

end Monoid

/-- Zero has arbitrarily long positive all-nonunit decompositions. -/
@[simp] theorem extendedNonunitFactorizationLength_zero
    {R : Type*} [CommMonoidWithZero R] [Nontrivial R] :
    extendedNonunitFactorizationLength (0 : R) = ⊤ := by
  apply top_unique
  rw [← ENat.iSup_natCast]
  apply iSup_le
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simpa [zero_pow hn] using
      natCast_le_extendedNonunitFactorizationLength_pow (x := (0 : R)) not_isUnit_zero n

end HereditaryAtomicity
