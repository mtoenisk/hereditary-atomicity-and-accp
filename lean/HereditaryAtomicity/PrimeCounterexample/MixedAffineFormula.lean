import HereditaryAtomicity.PrimeCounterexample.MixedAffineDivisors
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorSupport
import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

/-!
# Affine divisors of the finite mixed stages

On a common finite support the manuscript weight is eight times the total
degree of the seed hypersurface times the arithmetic residue degree, divided
by the field degree of the stage. The order is in the DVR of the original
affine height-one point.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineFormula

open MixedDivisorDegree MixedDivisorSupport MixedHeightOne MixedAffineDivisors MixedPrincipalSize
open AffinePerfection CharTwoCounterexample.SmallDivisorDescent UniqueFactorizationMonoid
open scoped nonZeroDivisors

noncomputable section

attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] [Finite ι]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]

local notation "S" => Seed ι k
local notation "K₀" => FractionRing S
local notation "L₀" => FractionRing B

variable [IsNoetherianRing B]

/-- Affine order at a genuine height-one divisor of the current stage. -/
def affineOrder (P : HeightOnePoint B) (z : B) : ℤ :=
  ord (closedPoint P) (algebraMap B (Base P) z)

/-- The weight for the image hypersurface and the arithmetic residue extension. -/
def weight (p : S) (P : HeightOnePoint B) : ℝ :=
  8 / (Module.finrank K₀ L₀ : ℝ) * p.totalDegree * P.val.asIdeal.inertiaDeg S

/-- The contribution of a hypersurface is the weighted sum over actual
affine divisors projecting to it. -/
theorem term_eq_intrinsic_sum (p : S) (hp : Prime p) (z : B) (hz : z ≠ 0) :
    (8 / (Module.finrank K₀ L₀ : ℝ)) * term B p z =
      ∑ Q : Fibre (hypersurface p hp) B,
        weight B p (originalPoint (hypersurface p hp) Q) *
          affineOrder B (originalPoint (hypersurface p hp) Q) z := by
  classical
  let q := hypersurface p hp
  simp only [term, dite_eq_left hp, contribution, fibreOrder, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  rw [inertiaDeg_originalPoint q Q, order_originalPoint q Q z hz]
  unfold affineOrder weight
  ring

/-- The finite list of seed hypersurfaces used throughout the descent of
the fixed dividend. -/
abbrev support (f : B) := (normalizedFactors (Algebra.intNorm S B f)).toFinset

/-- The weighted sum at the fixed support of the dividend, evaluated on any element. -/
def degreeOnSupport (f z : B) : ℝ :=
  ∑ p : support (ι := ι) (k := k) B f,
    let hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
    let q := hypersurface p.val hp
    ∑ Q : Fibre q B, weight B p.val (originalPoint q Q) * affineOrder B (originalPoint q Q) z

theorem degreeOnSupport_eq (f z : B) (hz : z ≠ 0) :
    degreeOnSupport (ι := ι) (k := k) B f z =
      (8 / (Module.finrank K₀ L₀ : ℝ)) * ((∑ p ∈ support (ι := ι) (k := k) B f, term B p z : ℤ) : ℝ) := by
  classical
  unfold degreeOnSupport
  push_cast
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p _
  exact (term_eq_intrinsic_sum B p.val (prime_of_normalized_factor p.val
    (Multiset.mem_toFinset.mp p.property)) z hz).symm

variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

/-- Every nonzero divisor of the dividend satisfies the full affine divisor
degree equation on its fixed support. -/
theorem size_eq_degreeOnSupport (f z : B) (hf : f ≠ 0) (hdiv : z ∣ f) :
    size (ι := ι) (k := k) B z = degreeOnSupport (ι := ι) (k := k) B f z := by
  have hz : z ≠ 0 := fun he => hf (zero_dvd_iff.mp (he ▸ hdiv))
  rw [degreeOnSupport_eq B f z hz, ← degree_eq_sum_on_dividend (ι := ι) (k := k) B f z hf hdiv]
  unfold size
  push_cast
  ring

omit [IsNoetherianRing B] [Finite ι] [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)] in
/-- Positive powers of a dividend cut out the same seed hypersurfaces. -/
theorem support_pow (f : B) {n : ℕ} (hn : 0 < n) :
    support (ι := ι) (k := k) B (f^n) = support (ι := ι) (k := k) B f := by
  classical
  simp only [support, map_pow, normalizedFactors_pow, Multiset.toFinset_nsmul _ _ hn.ne']

/-- Relative norms of divisors of f may divide a power of f. The original
support still computes their exact affine degree. -/
theorem size_eq_degreeOnSupport_of_dvd_pow (f z : B) (hf : f ≠ 0) {n : ℕ}
    (hn : 0 < n) (hdiv : z ∣ f^n) :
    size (ι := ι) (k := k) B z = degreeOnSupport (ι := ι) (k := k) B f z := by
  have hz := ne_zero_of_dvd_ne_zero (pow_ne_zero n hf) hdiv
  rw [size_eq_degreeOnSupport B (f^n) z (pow_ne_zero n hf) hdiv,
    degreeOnSupport_eq B (f^n) z hz, degreeOnSupport_eq B f z hz, support_pow B f hn]

/-- The same support gives the coefficient lower bounds used in ordinary descent. -/
theorem degreeOnSupport_le_size (f z : B) (hz : z ≠ 0) :
    degreeOnSupport (ι := ι) (k := k) B f z ≤ size (ι := ι) (k := k) B z := by
  rw [degreeOnSupport_eq B f z hz]
  have h := sum_on_dividend_le (ι := ι) (k := k) B f z hz
  have h' : ((∑ p ∈ support (ι := ι) (k := k) B f, term B p z : ℤ) : ℝ) ≤
      (Algebra.intNorm S B z).totalDegree := by exact_mod_cast h
  calc
    _ ≤ (8 / (Module.finrank K₀ L₀ : ℝ)) * (Algebra.intNorm S B z).totalDegree :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by unfold size; ring

end
end HereditaryAtomicity.PrimeCounterexample.MixedAffineFormula
