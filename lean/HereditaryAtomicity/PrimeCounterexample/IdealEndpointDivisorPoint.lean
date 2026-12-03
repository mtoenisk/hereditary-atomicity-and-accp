import HereditaryAtomicity.AffinePerfection.HeightSupport
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! # Divisorial zeros in a finite extension of a normal domain

A nonzero nonunit cuts out a codimension-one component. In an integral
extension of a normal domain its generic point contracts to a point of the
same height on the base.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint

open AffinePerfection

/-- A nonzero nonunit has a genuine height-one zero, minimal over its
principal ideal. -/
theorem exists_heightOne_minimal_zero {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] {y : B} (hy : y ≠ 0) (hnu : ¬ IsUnit y) :
    ∃ Q : HeightOnePoint B, Q.1.asIdeal ∈ (Ideal.span {y}).minimalPrimes ∧ y ∈ Q.1.asIdeal := by
  obtain ⟨q, hq⟩ := (Ideal.span {y}).nonempty_minimalPrimes (by simpa using hnu)
  have hheight : q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {y}) q hq)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hy)).trans
      (Ideal.height_mono hq.le))
  exact ⟨⟨⟨q, hq.isPrime⟩, hheight⟩, hq, hq.le (Ideal.subset_span (by simp))⟩

variable (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {B : Type*} [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- Contraction of a prime divisor along a finite dominant map to a normal
base. Going down bounds its height above and integrality gives nonvanishing. -/
def contraction (Q : HeightOnePoint B) : HeightOnePoint A := by
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let I := Q.1.asIdeal.under A
  have hprime : I.IsPrime := Q.1.isPrime.comap _
  have hpos : I.height ≠ 0 := Ideal.height_eq_zero_iff_eq_bot.not.mpr
    (Ideal.under_ne_bot A (Ideal.ne_bot_of_height_eq_one Q.property))
  have hle : I.height ≤ Q.1.asIdeal.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown I Q.1.asIdeal]
    exact le_self_add
  exact ⟨⟨I, hprime⟩, le_antisymm (hle.trans_eq Q.property) (Order.one_le_iff_ne_zero.mpr hpos)⟩

/-- A nonzero nonunit in the finite stage vanishes over an actual
codimension-one point of the old stage. -/
theorem exists_point_over_zero (y : B) (hy : y ≠ 0) (hnu : ¬ IsUnit y) :
    ∃ (P : HeightOnePoint A) (Q : HeightOnePoint B),
      Q.val.asIdeal.under A = P.val.asIdeal ∧ y ∈ Q.val.asIdeal := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  obtain ⟨Q, _, hQ⟩ := exists_heightOne_minimal_zero hy hnu
  exact ⟨contraction A Q, Q, rfl, hQ⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint
