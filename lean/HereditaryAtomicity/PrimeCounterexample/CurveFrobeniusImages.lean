import HereditaryAtomicity.PrimeCounterexample.FixedFieldCurve

/-! # Distinguishing the normal non-ACCP subrings of a fixed-field curve -/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

variable {D : Type*} [CommRing D] [IsDomain D] {p : ℕ} [Fact p.Prime] [CharP D p]

/-- An atom of a positive characteristic domain witnesses every strict inclusion
between consecutive Frobenius images. -/
theorem strictAnti_frobenius_ranges {w : D} (hw : Irreducible w) :
    StrictAnti (fun i : ℕ => (iterateFrobenius D p i).range) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨iterateFrobenius D p 1 x, (iterateFrobenius_add_apply D p i 1 x).symm⟩
  · intro heq
    have hmem : iterateFrobenius D p i w ∈ (iterateFrobenius D p (i+1)).range :=
      heq ▸ ⟨w, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    rw [iterateFrobenius_add_apply] at hb
    have h := iterateFrobenius_inj D p i hb
    have hbpow : b^p = w := by simpa only [iterateFrobenius_def, pow_one] using h
    exact (not_irreducible_pow (Fact.out : p.Prime).ne_one) (by rwa [hbpow] : Irreducible (b^p))

private noncomputable def frobeniusImageEquiv (b : ℕ) :
    D ≃+* (iterateFrobenius D p b).range :=
  let f := iterateFrobenius D p b
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => iterateFrobenius_inj D p b (congrArg Subtype.val he), f.rangeRestrict_surjective⟩

variable [Algebra (ZMod p) D] [Algebra (CurveSeed.Ring p) D]
    [Algebra (ZMod p) (FractionRing D)] {e y : ℕ → D}

/-- The Frobenius images of the curve form a strictly descending sequence
of unital subrings. Factoring the first endpoint gives an atom witnessing
strictness at every level. -/
theorem FixedFieldCurve.strictAnti_frobenius_images (H : FixedFieldCurve p D e y) :
    StrictAnti (fun i : ℕ => (iterateFrobenius D p i).range) := by
  obtain ⟨w, hw, hp⟩ := H.weakACCP.1 (e 0) (H.nonzeroNonunits 0).1.1
  have hne : w ≠ 0 := by
    intro h
    exact (H.nonzeroNonunits 0).1.2 (hp.isUnit_iff.mp (by simp [h]))
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  exact strictAnti_frobenius_ranges (hw a ha)

/-- The Frobenius exponents of the normal non-ACCP subrings are unique. Each
image has a strict chain since Frobenius identifies it with the ambient ring. -/
theorem FixedFieldCurve.normal_nonACCP_iff_unique_frobenius (H : FixedFieldCurve p D e y)
    (S : Subring D) (hn : IsIntegrallyClosed S) :
    ¬ WfDvdMonoid S ↔ ∃! b : ℕ, S = (iterateFrobenius D p b).range := by
  constructor
  · intro hbad
    obtain ⟨b, hb⟩ := (H.normalSubrings S hn).2 hbad
    exact ⟨b, hb, fun c hc => H.strictAnti_frobenius_images.injective (hc.symm.trans hb)⟩
  · rintro ⟨b, rfl, _⟩ hacc
    exact H.not_accp (wfDvdMonoid_of_ringEquiv (frobeniusImageEquiv (p := p) b) hacc)

/-- Every member of the classified family is normal and fails ACCP. -/
theorem FixedFieldCurve.frobenius_range_properties (H : FixedFieldCurve p D e y) (b : ℕ) :
    IsIntegrallyClosed (iterateFrobenius D p b).range ∧ ¬ WfDvdMonoid (iterateFrobenius D p b).range := by
  have := H.normal
  let iso := frobeniusImageEquiv (D := D) (p := p) b
  exact ⟨IsIntegrallyClosed.of_equiv iso, fun h => H.not_accp (wfDvdMonoid_of_ringEquiv iso h)⟩

end HereditaryAtomicity.PrimeCounterexample
