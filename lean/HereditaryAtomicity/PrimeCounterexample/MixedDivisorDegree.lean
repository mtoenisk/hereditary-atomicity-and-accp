import HereditaryAtomicity.PrimeCounterexample.MixedHeightOne
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The affine divisor-degree formula over a polynomial seed

Group the irreducible factors of the global integral norm by their seed
hypersurface. The order at that hypersurface is the sum of the orders on the
actual finite normal localization, counted with arithmetic residue degrees.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorDegree

open MvPolynomial UniqueFactorizationMonoid AffinePerfection MixedHeightOne
open CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors WithZero

noncomputable section
attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k]
abbrev Seed (ι k : Type*) [Field k] := MvPolynomial ι k

private theorem totalDegree_prod (s : Multiset (Seed ι k)) (hs : (0 : Seed ι k) ∉ s) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := fun e => hs (by simp [e])
    have hs' : (0 : Seed ι k) ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    rw [Multiset.prod_cons, totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero hs'), ih hs']
    simp

/-- The arithmetic degree of a hypersurface divisor, with repeated factors counted. -/
theorem totalDegree_eq_sum_multiplicity (f : Seed ι k) (hf : f ≠ 0) :
    f.totalDegree = ∑ p ∈ (normalizedFactors f).toFinset, p.totalDegree * multiplicity p f := by
  classical
  let s := normalizedFactors f
  have hassoc : Associated s.prod f := prod_normalizedFactors hf
  have hs : s.prod ≠ 0 := hassoc.ne_zero_iff.mpr hf
  calc
    _ = s.prod.totalDegree := le_antisymm (totalDegree_le_of_dvd_of_isDomain hassoc.symm.dvd hs)
      (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hf)
    _ = (s.map totalDegree).sum := totalDegree_prod s (zero_notMem_normalizedFactors f)
    _ = ∑ p ∈ s.toFinset, s.count p • p.totalDegree := Finset.sum_multiset_map_count _ _
    _ = _ := Finset.sum_congr rfl fun p hp => by
      have hp' : p ∈ normalizedFactors f := Multiset.mem_toFinset.mp hp
      rw [multiplicity_eq_count_normalizedFactors (prime_of_normalized_factor p hp').irreducible hf,
        normalize_normalized_factor p hp', nsmul_eq_mul, mul_comm]
      rfl

variable [Finite ι]

/-- The prime cut out by an irreducible equation has codimension one. -/
def hypersurface (p : Seed ι k) (hp : Prime p) : HeightOnePoint (Seed ι k) :=
  ⟨⟨Ideal.span {p}, Ideal.isPrime_span_singleton_of_prime hp⟩,
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero) hp.not_isUnit⟩

/-- Localizing the seed at a hypersurface measures exactly its factor multiplicity. -/
theorem hypersurface_order (p : Seed ι k) (hp : Prime p) (f : Seed ι k) (hf : f ≠ 0) :
    ord (closedPoint (hypersurface p hp)) (algebraMap _ (Base (hypersurface p hp)) f) =
      (multiplicity p f : ℤ) := by
  let q := hypersurface p hp
  let V := Base q
  let P := closedPoint q
  let φ := algebraMap (Seed ι k) V
  have hinj : Function.Injective φ := IsLocalization.injective _ q.1.asIdeal.primeCompl_le_nonZeroDivisors
  have hmax : P.asIdeal = Ideal.span {φ p} := by
    change IsLocalRing.maximalIdeal V = _
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.1.asIdeal V]
    change (Ideal.span {p}).map φ = _
    rw [Ideal.map_span, Set.image_singleton]
  have hvp := P.intValuation_singleton ((map_ne_zero_iff _ hinj).mpr hp.ne_zero) hmax
  have hfin := finiteMultiplicity_of_emultiplicity_eq_natCast
    (emultiplicity_eq_count_normalizedFactors hp.irreducible hf)
  obtain ⟨u, hu, hpu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hu' : φ u ∉ P.asIdeal := fun h => hpu (Ideal.mem_span_singleton.mp
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff V q.1.asIdeal u).mp h))
  have hvu := IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hu'
  change -WithZero.log (P.intValuation (φ f)) = _
  conv_lhs => rw [hu, map_mul, map_pow, map_mul, map_pow, hvp, hvu, mul_one]
  simp [← WithZero.exp_nsmul]

variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]

/-- The arithmetic fibre contribution above one actual seed hypersurface. -/
def contribution (p : Seed ι k) (hp : Prime p) (z : B) : ℤ :=
  let q := hypersurface p hp
  p.totalDegree * fibreOrder (closedPoint q) (algebraMap B (Stage q B) z)

/-- The degree of the affine norm is the sum of the actual local divisor
orders with hypersurface and residue-field degrees. The finite indexing set
is obtained from the norm itself. -/
theorem norm_totalDegree_eq_affine_divisor
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]
    (z : B) (hz : z ≠ 0) :
    let f := Algebra.intNorm (Seed ι k) B z
    (f.totalDegree : ℤ) = ∑ p : (normalizedFactors f).toFinset,
      contribution B p.val (prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)) z := by
  classical
  let S := Seed ι k
  have : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
  let f := Algebra.intNorm S B z
  have hf : f ≠ 0 := Algebra.intNorm_ne_zero.mpr hz
  change (f.totalDegree : ℤ) = _
  rw [totalDegree_eq_sum_multiplicity f hf, Nat.cast_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p _
  have hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
  let q := hypersurface p.val hp
  have H := globalNorm_order_eq_fibreOrder q B z hz
  rw [hypersurface_order p.val hp f hf] at H
  exact_mod_cast congrArg (fun t : ℤ => (p.val.totalDegree : ℤ) * t) H

end
end HereditaryAtomicity.PrimeCounterexample.MixedDivisorDegree
