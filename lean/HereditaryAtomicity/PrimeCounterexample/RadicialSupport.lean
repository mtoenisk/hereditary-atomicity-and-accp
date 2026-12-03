import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Tactic.Ring

/-!
# Clearing denominators over a minimal conductor prime

If an integral extension has only one prime over a given prime, a principal
ideal avoiding the prime upstairs contains a scalar avoiding it downstairs.
This makes the denominator supplied by localization available in the base
ring, even for nonflat extensions.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Every ideal avoiding a unique prime in a fibre meets the complement of the
base prime. This is lying over applied to the quotient by the ideal. -/
theorem exists_scalar_notMem_of_unique_prime_over [Algebra.IsIntegral R B]
    (Q : Ideal B) [Q.IsPrime]
    (hunique : ∀ Q' : Ideal B, Q'.IsPrime → Q'.under R = Q.under R → Q' = Q)
    (I : Ideal B) (hI : ¬ I ≤ Q) :
    ∃ s : R, s ∉ Q.under R ∧ algebraMap R B s ∈ I := by
  have h : ¬ I.under R ≤ Q.under R := by
    intro hle
    obtain ⟨Q', hIQ', hQ', hQ'R⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Q.under R) I hle
    exact hI (hunique Q' hQ' hQ'R ▸ hIQ')
  obtain ⟨s, hsI, hsQ⟩ := SetLike.not_le_iff_exists.mp h
  exact ⟨s, hsQ, hsI⟩

/-- A denominator outside `Q` divides the image of a denominator outside its
contraction, for integral extensions with injective map on spectra. -/
theorem exists_scalar_dvd_of_notMem_prime [Algebra.IsIntegral R B]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R B)))
    (Q : Ideal B) [Q.IsPrime] {d : B} (hd : d ∉ Q) :
    ∃ s : R, s ∉ Q.under R ∧ d ∣ algebraMap R B s := by
  have hunique (Q' : Ideal B) (hQ' : Q'.IsPrime) (he : Q'.under R = Q.under R) : Q' = Q := by
    have h := hinj (a₁ := (⟨Q', hQ'⟩ : PrimeSpectrum B)) (a₂ := ⟨Q, inferInstance⟩)
      (PrimeSpectrum.ext he)
    exact congrArg PrimeSpectrum.asIdeal h
  obtain ⟨s, hs, hsd⟩ := exists_scalar_notMem_of_unique_prime_over Q hunique
    (Ideal.span {d}) (fun h => hd (h (Ideal.subset_span (Set.mem_singleton d))))
  exact ⟨s, hs, Ideal.mem_span_singleton.mp hsd⟩

/-- At a minimal prime of an ideal, an element of that prime has a power in
the ideal after multiplication by a scalar whose contraction avoids the prime. -/
theorem exists_scalar_mul_pow_mem_of_minimalPrime [Algebra.IsIntegral R B]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R B)))
    (I Q : Ideal B) [Q.IsPrime] (hQ : Q ∈ I.minimalPrimes) {x : B} (hx : x ∈ Q) :
    ∃ s : R, s ∉ Q.under R ∧ ∃ n : ℕ, algebraMap R B s * x ^ n ∈ I := by
  let L := Localization.AtPrime Q
  have hxL : algebraMap B L x ∈ (I.map (algebraMap B L)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L Q I hQ]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := hxL
  rw [← map_pow] at hn
  obtain ⟨d, hd, hdx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl L I (x ^ n)).mp hn
  obtain ⟨s, hs, a, ha⟩ := exists_scalar_dvd_of_notMem_prime hinj Q hd
  refine ⟨s, hs, n, ?_⟩
  rw [ha, mul_comm d a, mul_assoc]
  exact I.mul_mem_left a hdx

/-- For a radical conductor the exponent can be removed. Thus the scalar
multiple of the residue error itself is already in the conductor. -/
theorem exists_scalar_mul_mem_of_radical_minimalPrime [Algebra.IsIntegral R B]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R B)))
    (I Q : Ideal B) [Q.IsPrime] (hI : I.IsRadical)
    (hQ : Q ∈ I.minimalPrimes) {x : B} (hx : x ∈ Q) :
    ∃ s : R, s ∉ Q.under R ∧ algebraMap R B s * x ∈ I := by
  obtain ⟨s, hs, n, hsn⟩ := exists_scalar_mul_pow_mem_of_minimalPrime hinj I Q hQ hx
  refine ⟨s, hs, ?_⟩
  rw [← hI.radical]
  refine ⟨n + 1, ?_⟩
  have h := I.mul_mem_left ((algebraMap R B s) ^ n * x) hsn
  convert h using 1
  rw [mul_pow, pow_succ, pow_succ]
  ring

end HereditaryAtomicity.PrimeCounterexample
