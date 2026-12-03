import Factorization.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Lengths of all nonunit decompositions

These lengths use actual finite products up to source units and require no
atomicity. An exact finite length is represented by a greatest-element proof;
unbounded sets are never assigned a natural-number supremum.
-/
namespace HereditaryAtomicity

variable {R : Type*} [CommMonoid R] {x y : R}

/-- All lengths of nonunit decompositions, with source units absorbed by association. -/
def nonunitFactorizationLengths (x : R) : Set ℕ :=
  {n | ∃ factors : Multiset R,
    (∀ a ∈ factors, ¬ IsUnit a) ∧ Associated factors.prod x ∧ factors.card = n}

/-- The literal finite supremum: `L` is both attained and bounds every length. -/
def IsMaxNonunitFactorizationLength (x : R) (L : ℕ) : Prop :=
  IsGreatest (nonunitFactorizationLengths x) L

/-- Nonunits have a length-one decomposition without an atomicity hypothesis. -/
theorem one_mem_nonunitFactorizationLengths (hx : ¬ IsUnit x) :
    1 ∈ nonunitFactorizationLengths x := by
  refine ⟨{x}, ?_, ?_, by simp⟩
  · simpa using hx
  · simp

/-- Every element has a nonunit decomposition; units use the empty product. -/
theorem nonunitFactorizationLengths_nonempty (x : R) :
    (nonunitFactorizationLengths x).Nonempty := by
  by_cases hx : IsUnit x
  · refine ⟨0, 0, by simp, ?_, by simp⟩
    simpa using (associated_one_iff_isUnit.mpr hx).symm
  · exact ⟨1, one_mem_nonunitFactorizationLengths hx⟩

/-- Association preserves exactly the all-nonunit length set. -/
theorem nonunitFactorizationLengths_eq_of_associated (hxy : Associated x y) :
    nonunitFactorizationLengths x = nonunitFactorizationLengths y := by
  ext n
  constructor
  · rintro ⟨s, hs, hsx, hn⟩
    exact ⟨s, hs, hsx.trans hxy, hn⟩
  · rintro ⟨s, hs, hsy, hn⟩
    exact ⟨s, hs, hsy.trans hxy.symm, hn⟩

/-- Boundedness here agrees exactly with the foundation's all-nonunit bound. -/
theorem hasBoundedFactorizations_iff_nonunitFactorizationLengths_bddAbove :
    Factorization.HasBoundedFactorizations x ↔ BddAbove (nonunitFactorizationLengths x) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rintro n ⟨s, hs, hsx, rfl⟩
    exact hN s hs hsx
  · rintro ⟨N, hN⟩
    exact ⟨N, fun s hs hsx => hN ⟨s, hs, hsx, rfl⟩⟩

/-- A bounded all-nonunit length set has an attained greatest length. -/
theorem hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength :
    Factorization.HasBoundedFactorizations x ↔ ∃ L, IsMaxNonunitFactorizationLength x L := by
  classical
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := hasBoundedFactorizations_iff_nonunitFactorizationLengths_bddAbove.mp hx
    obtain ⟨k, hk⟩ := nonunitFactorizationLengths_nonempty x
    refine ⟨Nat.findGreatest (fun n => n ∈ nonunitFactorizationLengths x) N,
      Nat.findGreatest_spec (hN hk) hk, ?_⟩
    intro n hn
    exact Nat.le_findGreatest (hN hn) hn
  · rintro ⟨L, hL⟩
    exact hasBoundedFactorizations_iff_nonunitFactorizationLengths_bddAbove.mpr ⟨L, hL.2⟩

/-- Every exact finite length is attained by an actual source decomposition. -/
theorem IsMaxNonunitFactorizationLength.attained {L : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L) :
    ∃ factors : Multiset R, (∀ a ∈ factors, ¬ IsUnit a) ∧
      Associated factors.prod x ∧ factors.card = L := hL.1

/-- The exact finite length bounds every source decomposition. -/
theorem IsMaxNonunitFactorizationLength.card_le {L : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L)
    (factors : Multiset R) (hn : ∀ a ∈ factors, ¬ IsUnit a)
    (hfac : Associated factors.prod x) : factors.card ≤ L :=
  hL.2 ⟨factors, hn, hfac, rfl⟩

/-- The exact finite length is positive for every nonunit. -/
theorem IsMaxNonunitFactorizationLength.pos {L : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L) (hx : ¬ IsUnit x) : 0 < L :=
  lt_of_lt_of_le Nat.zero_lt_one (hL.2 (one_mem_nonunitFactorizationLengths hx))

/-- An exact maximum supplies the foundational bounded-factorization predicate. -/
theorem IsMaxNonunitFactorizationLength.hasBoundedFactorizations {L : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L) : Factorization.HasBoundedFactorizations x :=
  hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength.mpr ⟨L, hL⟩

/-- The exact maximum is unique. -/
theorem IsMaxNonunitFactorizationLength.unique {L M : ℕ}
    (hL : IsMaxNonunitFactorizationLength x L)
    (hM : IsMaxNonunitFactorizationLength x M) : L = M :=
  le_antisymm (hM.2 hL.1) (hL.2 hM.1)

end HereditaryAtomicity
