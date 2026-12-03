import HereditaryAtomicity.DirectedPrincipal
import HereditaryAtomicity.SparseProductCut
import HereditaryAtomicity.IntegralDegree

/-!
# Uniform thinning and square divisibility

A uniformly bounded positive power turns sufficiently small source elements into
an actual square-divisible sequence. The sequence and divisibilities belong to
the original domain, rather than to its normalization.
-/

open scoped NNReal
noncomputable section
namespace HereditaryAtomicity

/-- A uniform powered-divisibility step constructs a square-divisible sequence
in the source domain. -/
theorem exists_squareDivisibleSequence_of_power_division
    {R : Type*} [CommRing R] [IsDomain R] (d : ℕ) (hd : 0 < d)
    (hstart : ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x)
    (hstep : ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ y : R, y ≠ 0 ∧ ¬ IsUnit y ∧ y ^ (2 * d) ∣ x ^ d) :
    ∃ a : ℕ → R, IsSquareDivisibleSequence a := by
  classical
  let S := {x : R // x ≠ 0 ∧ ¬ IsUnit x}
  have hnext : ∀ x : S, ∃ y : S, (y : R) ^ (2 * d) ∣ (x : R) ^ d := by
    intro x
    obtain ⟨y, hy0, hynu, hy⟩ := hstep x x.property.1 x.property.2
    exact ⟨⟨y, hy0, hynu⟩, hy⟩
  choose next hnext using hnext
  obtain ⟨x, hx0, hxnu⟩ := hstart
  let t : ℕ → S := fun n => Nat.rec ⟨x, hx0, hxnu⟩ (fun _ z => next z) n
  refine ⟨fun n => (t n).val ^ d, ?_⟩
  refine ⟨fun n => pow_ne_zero _ (t n).property.1, ?_, ?_⟩
  · intro n h
    exact (t n).property.2 ((isUnit_pow_iff hd.ne').mp h)
  · intro n
    have h := hnext (t n)
    change ((next (t n)).val ^ d) ^ 2 ∣ (t n).val ^ d
    rw [← pow_mul, Nat.mul_comm d 2]
    exact h

/-- Uniformly small source elements, positive uniform minima and a uniform
integral degree construct a square-divisible sequence in the source. -/
theorem exists_squareDivisibleSequence_of_uniform_smallness
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ι : Type*}
    (v : ι → Valuation K ℝ≥0) {d : ℕ} (hd : 0 < d)
    (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (hmem : ∀ z : K, z ≠ 0 →
      (∀ i, 0 ≤ realValuationOrder (v i) z) → z ∈ integralClosure R K)
    (hmin : ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ μ : ℝ, 0 < μ ∧ ∀ i, μ ≤ realValuationOrder (v i) (algebraMap R K x))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ y : R, y ≠ 0 ∧ ¬ IsUnit y ∧
      ∀ i, realValuationOrder (v i) (algebraMap R K y) < ε) :
    ∃ a : ℕ → R, IsSquareDivisibleSequence a := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨x, hx0, hxnu, _⟩ := hsmall 1 zero_lt_one
  apply exists_squareDivisibleSequence_of_power_division d hd ⟨x, hx0, hxnu⟩
  intro x hx0 hxnu
  obtain ⟨μ, hμ, hμlower⟩ := hmin x hx0 hxnu
  obtain ⟨y, hy0, hynu, hy⟩ := hsmall (μ / (2 * d)) (div_pos hμ (by positivity))
  refine ⟨y, hy0, hynu, ?_⟩
  have hxK : algebraMap R K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx0
  have hyK : algebraMap R K y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hy0
  apply dvd_pow_of_integralDegreeLE R K hdeg x (y ^ (2 * d)) (pow_ne_zero _ hy0)
  rw [map_pow]
  apply hmem _ (div_ne_zero hxK (pow_ne_zero _ hyK))
  intro i
  rw [realValuationOrder_div _ hxK (pow_ne_zero _ hyK), realValuationOrder_pow]
  have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mp (hy i)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [hμlower i]

/-- If square-divisible source sequences are excluded, the preceding thinning
argument forces a positive uniform lower bound detected by some branch. -/
theorem positive_uniform_floor_of_no_squareDivisibleSequence
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ι : Type*}
    (v : ι → Valuation K ℝ≥0) {d : ℕ} (hd : 0 < d)
    (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (hmem : ∀ z : K, z ≠ 0 →
      (∀ i, 0 ≤ realValuationOrder (v i) z) → z ∈ integralClosure R K)
    (hmin : ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ μ : ℝ, 0 < μ ∧ ∀ i, μ ≤ realValuationOrder (v i) (algebraMap R K x))
    (hseq : ¬ ∃ a : ℕ → R, IsSquareDivisibleSequence a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ i, ε ≤ realValuationOrder (v i) (algebraMap R K x) := by
  classical
  by_contra! h
  apply hseq
  apply exists_squareDivisibleSequence_of_uniform_smallness R K v hd hdeg hmem hmin
  intro ε hε
  exact h ε hε

end HereditaryAtomicity
