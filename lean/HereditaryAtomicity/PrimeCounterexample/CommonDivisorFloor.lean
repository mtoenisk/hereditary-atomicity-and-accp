import HereditaryAtomicity.PrimeCounterexample.DivisorFloor
import Factorization.WeakACCP

/-! # A lower bound for common divisors of a tuple

In the two-endpoint construction different entries of a residual tuple can rule out small factors
from the two endpoint chains. A lower bound shared by the common divisors
suffices to finish the common division of the tuple.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Termination of common division needs just one nonzero entry and a
positive cost for each common nonunit divisor of the original entries. -/
theorem exists_maximalCommonDivisor_of_floor (L : NonnegativeAdditiveLength D)
    (t : Finset D) {x : D} (hx : x ∈ t) (hx0 : x ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ u : D, (∀ v ∈ t, u ∣ v) → ¬ IsUnit u → δ ≤ L.degree u) :
    ∃ d : D, IsMaximalCommonDivisor t d := by
  classical
  by_contra! hno
  have common (n : ℕ) : ∃ d : D, (∀ v ∈ t, d ∣ v) ∧ (n : ℝ) * δ ≤ L.degree d := by
    induction n with
    | zero => exact ⟨1, fun v _ => one_dvd v, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, hcost⟩ := ih
      have hn : ¬ ∀ u : D, (∀ v ∈ t, d * u ∣ v) → IsUnit u := fun H => hno d ⟨hd, H⟩
      push Not at hn
      obtain ⟨u, hdu, hnu⟩ := hn
      have hdu0 : d * u ≠ 0 := ne_zero_of_dvd_ne_zero hx0 (hdu x hx)
      have hu := hfloor u (fun v hv => (dvd_mul_left u d).trans (hdu v hv)) hnu
      refine ⟨d * u, hdu, ?_⟩
      rw [L.map_mul d u (left_ne_zero_of_mul hdu0) (right_ne_zero_of_mul hdu0), Nat.cast_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (L.degree x / δ)
  obtain ⟨d, hd, hcost⟩ := common n
  obtain ⟨q, hq⟩ := hd x hx
  have hne : d * q ≠ 0 := hq ▸ hx0
  rw [hq, L.map_mul d q (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hn
  have hh := (div_lt_iff₀ hδ).mp hn
  have hqpos := L.nonneg q (right_ne_zero_of_mul hne)
  linarith

/-- For the reduced tuple left after common powers of the endpoints are
removed, only the common divisors of size less than one require a cutoff. -/
theorem exists_maximalCommonDivisor_of_residual_floor (L : NonnegativeAdditiveLength D)
    (t : Finset D) (c : D) (hc : c ≠ 0) {x : D} (hx : x ∈ t) (hx0 : x ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hfloor : ∀ u : D, (∀ v ∈ t, u ∣ v) → ¬ IsUnit u →
      L.degree u < 1 → δ ≤ L.degree u) [DecidableEq D] :
    ∃ d : D, IsMaximalCommonDivisor (t.image (c * ·)) (c * d) := by
  obtain ⟨d, hd⟩ := exists_maximalCommonDivisor_of_floor L t hx hx0 (lt_min hδ zero_lt_one)
    (fun u hu hnu => by
      by_cases h : L.degree u < 1
      · exact (min_le_left _ _).trans (hfloor u hu hnu h)
      · exact (min_le_right _ _).trans (le_of_not_gt h))
  exact ⟨d, hd.mul_left hc⟩

end HereditaryAtomicity.PrimeCounterexample
