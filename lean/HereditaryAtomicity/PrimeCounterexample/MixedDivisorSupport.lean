import HereditaryAtomicity.PrimeCounterexample.MixedDivisorDegree

/-!
# A fixed finite support for the higher-dimensional affine degree

The hypersurface support of the norm of a fixed dividend computes the full
affine norm degree of each divisor. For all other functions in the stage
the same nonnegative contributions give a lower bound for their degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorSupport

open MixedDivisorDegree MixedHeightOne UniqueFactorizationMonoid
open scoped nonZeroDivisors

noncomputable section

attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] [Finite ι]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

local notation "S" => Seed ι k

/-- The full arithmetic contribution over a seed hypersurface, extended by
zero to nonprime equations for use with finite supports. -/
def term (p : S) (z : B) : ℤ :=
  open Classical in if hp : Prime p then contribution B p hp z else 0

theorem term_eq_multiplicity (p : S) (hp : Prime p) (z : B) (hz : z ≠ 0) :
    term B p z = (p.totalDegree : ℤ) * multiplicity p (Algebra.intNorm S B z) := by
  classical
  have : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
  have hn := (Algebra.intNorm_ne_zero (A := S) (B := B)).mpr hz
  simp only [term, dite_eq_left hp, contribution]
  rw [← globalNorm_order_eq_fibreOrder _ _ _ hz, hypersurface_order p hp _ hn]

theorem term_nonneg (p : S) (z : B) (hz : z ≠ 0) : 0 ≤ term B p z := by
  classical
  by_cases hp : Prime p
  · rw [term_eq_multiplicity B p hp z hz]
    positivity
  · simp [term, hp]

private theorem term_eq_zero_outside (p : S) (hn : normalize p = p) (z : B) (hz : z ≠ 0)
    (hmiss : p ∉ normalizedFactors (Algebra.intNorm S B z)) : term B p z = 0 := by
  classical
  by_cases hp : Prime p
  · have : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
    rw [term_eq_multiplicity B p hp z hz,
      multiplicity_eq_count_normalizedFactors hp.irreducible (Algebra.intNorm_ne_zero.mpr hz),
      hn, Multiset.count_eq_zero.mpr hmiss]
    simp
  · simp [term, hp]

/-- The integer degree formula in the form of a sum over an ordinary finset. -/
theorem degree_eq_sum (z : B) (hz : z ≠ 0) :
    ((Algebra.intNorm S B z).totalDegree : ℤ) =
      ∑ p ∈ (normalizedFactors (Algebra.intNorm S B z)).toFinset, term B p z := by
  classical
  rw [norm_totalDegree_eq_affine_divisor (ι := ι) (k := k) B z hz]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p _
  simp only [term, dite_eq_left (prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property))]

/-- The same hypersurface support bounds the degree of every coefficient,
even when it has affine zeroes away from the dividend. -/
theorem sum_on_dividend_le (f z : B) (hz : z ≠ 0) :
    ∑ p ∈ (normalizedFactors (Algebra.intNorm S B f)).toFinset, term B p z ≤
      ((Algebra.intNorm S B z).totalDegree : ℤ) := by
  classical
  rw [degree_eq_sum (ι := ι) (k := k) B z hz]
  let s := (normalizedFactors (Algebra.intNorm S B f)).toFinset
  let t := (normalizedFactors (Algebra.intNorm S B z)).toFinset
  have heq : ∑ p ∈ s ∩ t, term B p z = ∑ p ∈ s, term B p z := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hm
    have hpt : p ∉ t := fun H => hm (Finset.mem_inter.mpr ⟨hp, H⟩)
    exact term_eq_zero_outside B p (normalize_normalized_factor _ (Multiset.mem_toFinset.mp hp))
      z hz (fun H => hpt (Multiset.mem_toFinset.mpr H))
  change (∑ p ∈ s, _) ≤ ∑ p ∈ t, _
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun p _ _ => term_nonneg B p z hz)

/-- For a divisor the finite support of the dividend computes its exact
degree, with no factorization of the divisor required. -/
theorem degree_eq_sum_on_dividend (f z : B) (hf : f ≠ 0) (hzf : z ∣ f) :
    ((Algebra.intNorm S B z).totalDegree : ℤ) =
      ∑ p ∈ (normalizedFactors (Algebra.intNorm S B f)).toFinset, term B p z := by
  classical
  have hz : z ≠ 0 := fun h => hf (zero_dvd_iff.mp (h ▸ hzf))
  have : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (Algebra.intNorm_ne_zero.mpr hz)
    (Algebra.intNorm_ne_zero.mpr hf)).mp (map_dvd (Algebra.intNorm S B) hzf)
  rw [degree_eq_sum (ι := ι) (k := k) B z hz]
  apply Finset.sum_subset (fun p hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp)))
  intro p hp hm
  exact term_eq_zero_outside B p (normalize_normalized_factor _ (Multiset.mem_toFinset.mp hp))
    z hz (fun H => hm (Multiset.mem_toFinset.mpr H))

end
end HereditaryAtomicity.PrimeCounterexample.MixedDivisorSupport
