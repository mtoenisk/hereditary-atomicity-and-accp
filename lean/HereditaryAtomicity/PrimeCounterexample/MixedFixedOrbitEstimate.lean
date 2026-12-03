import HereditaryAtomicity.PrimeCounterexample.MixedFixedOrbitProducts

/-! # A point-count criterion on the fixed representatives of a scheduled request -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField MixedSpecialization
open scoped Polynomial
open Classical

variable {A k Ω : Type*} [CommRing A] [Field k] [Finite k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (P : Labels A Ω)

/-- Distinct descended graphs are selected once over the old constants. -/
def fixedRepresentatives (m n : ℕ) : Finset P.points :=
  representatives (fun u : P.points => pointOrbitPolynomial P k m n u.val)

/-- The geometric degree of a representative sheet is determined at the old point. -/
def representativeDegree (m n : ℕ) (j : fixedRepresentatives (k := k) P m n) : ℕ :=
  if j.val.val P.e = 0 then n else m+n

/-- A uniform arithmetic estimate for the single list chosen over the old field
implies the estimate used by the adaptive tower on its complete protected list. -/
theorem uniformEntin_of_fixed_orbit_estimate {m n B period : ℕ} (hn : 0 < n)
    (hp : 0 < period)
    (h : ∀ (K : IntermediateField k Ω) [FiniteDimensional k K],
      (finrank k K).Prime → finrank k K ≡ 1 [MOD period] →
      finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] → B < Nat.card K →
      letI : Finite K := Module.finite_of_finite k
      letI : Fintype K := Fintype.ofFinite _
      (Nat.card K)^4 ≤ 2 * (∏ j, representativeDegree (k := k) P m n j) *
        (irreducibleCubics (fun j : fixedRepresentatives (k := k) P m n =>
          orbitAt P K m n j.val)).card) : UniformEntin P k m n := by
  classical
  refine ⟨B,period,hp,fun K _ hprime hper hcoord hsize => ?_⟩
  let : Finite K := Module.finite_of_finite k
  let : Fintype K := Fintype.ofFinite _
  have estimate := h K hprime hper hcoord hsize
  have same := congrArg Finset.card (irreducibleCubics_fixed_representatives P K m n hcoord)
  have bound : (Nat.card K)^4 ≤ 2 * (∏ j, representativeDegree (k := k) P m n j) *
      (goodCubics P K m n).card :=
    estimate.trans_eq (congrArg (fun a : ℕ => 2 * (∏ j, representativeDegree (k := k) P m n j) * a) same)
  apply bound.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  let R := fixedRepresentatives (k := k) P m n
  calc
    _ ≤ ∏ _j : R, (m+n) := Finset.prod_le_prod (fun j _ => by
      unfold representativeDegree
      split <;> omega)
    _ = (m+n)^R.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
      simpa only [Finset.card_univ,Fintype.card_coe] using Finset.card_le_card (Finset.subset_univ R))

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice
