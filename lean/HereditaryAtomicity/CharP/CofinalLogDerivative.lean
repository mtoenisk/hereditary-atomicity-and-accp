import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logarithmic derivatives of actual source products

The logarithmic derivative is taken in the specified field after the source
map. Leibniz gives its additive product formula. A nonzero source product
whose derivative equals its image therefore has logarithmic derivatives
summing to one; nonzeroness of its individual factors is derived.
-/

namespace HereditaryAtomicity.CharP.Cofinal

open scoped BigOperators

variable {S K : Type*} [CommRing S] [Field K] [Algebra S K]

/-- The actual field-valued logarithmic derivative of a source element. -/
def logDerivative (d : Derivation ℤ S K) (a : S) : K :=
  d a / algebraMap S K a

/-- Leibniz becomes addition after dividing by a nonzero product. -/
theorem logDerivative_mul (d : Derivation ℤ S K) (a b : S)
    (ha : algebraMap S K a ≠ 0) (hb : algebraMap S K b ≠ 0) :
    logDerivative d (a * b) = logDerivative d a + logDerivative d b := by
  simp only [logDerivative, d.leibniz, map_mul, Algebra.smul_def]
  field_simp
  ring

/-- The logarithmic derivative of a finite product is the sum of the actual
logarithmic derivatives of its factors. -/
theorem logDerivative_prod {ι : Type*} (d : Derivation ℤ S K)
    (s : Finset ι) (f : ι → S)
    (h : ∀ i ∈ s, algebraMap S K (f i) ≠ 0) :
    logDerivative d (∏ i ∈ s, f i) = ∑ i ∈ s, logDerivative d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDerivative]
  | @insert a s ha ih =>
      have hs : ∀ i ∈ s, algebraMap S K (f i) ≠ 0 :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        logDerivative_mul d (f a) _ (h a (Finset.mem_insert_self a s)) ?_, ih hs]
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr hs

/-- For an actual nonzero top whose derivative is itself, any finite source
factorization has logarithmic derivatives summing to one. -/
theorem sum_logDerivative_eq_one_of_prod {ι : Type*} (d : Derivation ℤ S K)
    (s : Finset ι) (f : ι → S) (t₀ : S)
    (hprod : (∏ i ∈ s, f i) = t₀)
    (hderiv : d t₀ = algebraMap S K t₀) (htop : algebraMap S K t₀ ≠ 0) :
    (∑ i ∈ s, logDerivative d (f i)) = 1 := by
  have hprod0 : (∏ i ∈ s, algebraMap S K (f i)) ≠ 0 := by
    rw [← map_prod, hprod]
    exact htop
  rw [← logDerivative_prod d s f (Finset.prod_ne_zero_iff.mp hprod0),
    hprod, logDerivative, hderiv, div_self htop]

end HereditaryAtomicity.CharP.Cofinal
