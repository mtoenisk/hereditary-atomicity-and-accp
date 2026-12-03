import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Descending the common endpoint quotient to the old nonnormal order -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain
open scoped WithZero

/-- The normalized order inequality at the zeros of the endpoint is enough
to put a tuple quotient in the original singular order. Its numerator
already clears the denominator at all the other closed points. -/
theorem quotient_mem_old_order_of_marked_bounds {K : Type*} [Field K] (A B : Subring K)
    [IsDedekindDomain B] [IsFractionRing B K] (hAB : A≤B) {e f : K}
    (he : e ∈ A) (hf : f ∈ A) (he₀ : e≠0) (k : ℕ)
    (hbound : ∀ Q : HeightOneSpectrum B, (⟨e,hAB he⟩ : B) ∈ Q.asIdeal →
      Q.intValuation ⟨f,hAB hf⟩ ≤ (Q.intValuation ⟨e,hAB he⟩)^k)
    (hmark : ∀ M : MaximalSpectrum A, (⟨e,he⟩ : A) ∈ M.asIdeal →
      B ≤ (LocalSubring.ofPrime A M.asIdeal).toSubring) : f/e^k ∈ A := by
  let a : B := ⟨e,hAB he⟩
  let b : B := ⟨f,hAB hf⟩
  have hB : f/e^k ∈ B := by
    obtain ⟨c,hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := B) K (f/e^k) (fun Q => by
      have h : Q.intValuation b ≤ (Q.intValuation a)^k := by
        by_cases heQ : a ∈ Q.asIdeal
        · exact hbound Q heQ
        rw [(Q.intValuation_eq_one_iff_mem_primeCompl a).mpr heQ,one_pow]
        exact Q.intValuation_le_one b
      have hne : (Q.valuation K e)^k ≠ 0 := pow_ne_zero _ ((Q.valuation K).ne_zero_iff.mpr he₀)
      rw [map_div₀,map_pow,div_le_iff₀ (pos_iff_ne_zero.mpr hne),one_mul]
      change Q.valuation K (algebraMap B K b) ≤ (Q.valuation K (algebraMap B K a))^k
      simpa only [Q.valuation_of_algebraMap] using h)
    exact hc ▸ c.property
  let I := DVRBase.denominatorIdeal A (f/e^k)
  have hI : I=⊤ := by
    by_contra h
    obtain ⟨M,hM,hIM⟩ := I.exists_le_maximal h
    have hk : (⟨e,he⟩ : A)^k ∈ I := by
      change e^k*(f/e^k) ∈ A
      rwa [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ he₀)]
    have hz := hM.isPrime.mem_of_pow_mem k (hIM hk)
    obtain ⟨s,hs,hc⟩ := (mem_stalk_iff A M).mp (hmark ⟨M,hM⟩ hz hB)
    exact hs (hIM hc)
  have h₁ : (1 : A) ∈ I := I.eq_top_iff_one.mp hI
  change (1 : K)*(f/e^k) ∈ A at h₁
  simpa only [one_mul] using h₁

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
