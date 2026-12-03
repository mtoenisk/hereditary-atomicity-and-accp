import HereditaryAtomicity.NonunitLengths
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Generic uniform linear bounds on nonunit power decompositions

This module contains only the commutative-monoid definition and finite-length
consequences. Actual normalization branch criteria remain in LinearPowerLengths.
-/

noncomputable section
namespace HereditaryAtomicity

/-- One positive real constant bounds all nonunit decompositions of all
positive powers. No atomicity or choice of a factorization is part of the definition. -/
def HasLinearPowerFactorBound {R : Type*} [CommMonoid R] (π : R) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ factors : Multiset R,
    (∀ a ∈ factors, ¬ IsUnit a) → Associated factors.prod (π^n) →
      (factors.card : ℝ) ≤ (n : ℝ) * C

/-- A uniform real linear bound bounds each specified positive power in the
literal natural-number all-nonunit sense. -/
theorem HasLinearPowerFactorBound.hasBoundedFactorizations
    {R : Type*} [CommMonoid R] {π : R}
    (hlinear : HasLinearPowerFactorBound π) {n : ℕ} (hn : 0 < n) :
    Factorization.HasBoundedFactorizations (π^n) := by
  obtain ⟨C, _, hC⟩ := hlinear
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) * C)
  refine ⟨N, fun factors hnu hfac => ?_⟩
  exact_mod_cast (hC n hn factors hnu hfac).trans hN

/-- A uniform linear bound also bounds each literal greatest attained length. -/
theorem HasLinearPowerFactorBound.max_length_le
    {R : Type*} [CommMonoid R] {π : R}
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n → ∀ factors : Multiset R,
      (∀ a ∈ factors, ¬ IsUnit a) → Associated factors.prod (π^n) →
        (factors.card : ℝ) ≤ (n : ℝ) * C)
    {n L : ℕ} (hn : 0 < n) (hL : IsMaxNonunitFactorizationLength (π^n) L) :
    (L : ℝ) ≤ (n : ℝ) * C := by
  obtain ⟨factors, hnu, hfac, hcard⟩ := hL.attained
  simpa only [hcard] using hC n hn factors hnu hfac

end HereditaryAtomicity
