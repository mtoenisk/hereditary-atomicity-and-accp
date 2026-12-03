import HereditaryAtomicity.ReturnedDenominator
import HereditaryAtomicity.EmbeddedLocalSubring

/-!
# Returned denominators congruent to one

A maximal localization of a semilocal domain of dimension at most one admits
an away denominator arbitrarily close to one in a specified nonzero principal
ideal of the stalk. The proof uses radical contraction and comaximal ideals.
It requires no normalization or valuation-profile hypothesis.
-/

noncomputable section
namespace HereditaryAtomicity

variable {D T : Type*} [CommRing D] [IsDomain D]
  [Finite (MaximalSpectrum D)] [Ring.KrullDimLE 1 D]
  [CommRing T] [IsDomain T] [Algebra D T]

/-- A prescribed principal congruence at the actual maximal stalk can be
combined with a single returned source denominator. -/
theorem exists_localization_denominator_congr_one
    (P : Ideal D) [P.IsMaximal] [IsLocalization.AtPrime T P]
    (a : T) (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ∃ s : D, IsLocalization.Away s T ∧
      algebraMap D T s - 1 ∈ Ideal.span ({a} : Set T) := by
  classical
  let : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T P
  let : Ring.KrullDimLE 1 T := by
    apply Ring.krullDimLE_iff.mpr
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P T]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans
      (Ring.krullDimLE_iff.mp inferInstance)
  let I : Ideal D := (Ideal.span ({a} : Set T)).comap (algebraMap D T)
  have hrad : I.radical = P := by
    dsimp only [I]
    rw [← Ideal.comap_radical, radical_span_eq_maximalIdeal ha0 hau]
    exact IsLocalization.AtPrime.under_maximalIdeal T P
  obtain ⟨t, ht, htloc⟩ :=
    exists_isLocalization_away_of_semilocal_dimensionLEOne P.primeCompl (T := T)
  let : IsLocalization.Away t T := htloc
  have hcop : IsCoprime I (Ideal.span ({t} : Set D)) := by
    apply Ideal.coprime_of_no_prime_ge
    intro Q hIQ htQ hQ
    have hPQ : P ≤ Q := by
      rw [← hrad]
      exact hQ.radical_le_iff.mpr hIQ
    have heq : P = Q := Ideal.IsMaximal.eq_of_le inferInstance hQ.ne_top hPQ
    exact ht (heq.symm ▸ htQ (Ideal.subset_span rfl))
  obtain ⟨i, hi, s, hs, his⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have hsP : s ∉ P := by
    intro hsP
    have hiP : i ∈ P := hrad ▸ Ideal.le_radical hi
    have h1 : (1 : D) ∈ P := his ▸ P.add_mem hiP hsP
    exact (inferInstance : P.IsMaximal).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  have hsu : IsUnit (algebraMap D T s) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff T P s).mpr hsP
  refine ⟨s, isLocalization_away_of_dvd_pow t s hsu
    ⟨1, by simpa only [pow_one] using Ideal.mem_span_singleton.mp hs⟩, ?_⟩
  have hsi : s - 1 = -i := by linear_combination his
  have hmem : s - 1 ∈ I := by
    rw [hsi]
    exact I.neg_mem hi
  simpa only [I, Ideal.mem_comap, map_sub, map_one] using hmem

/-- The congruence may be imposed at any positive power of a nonzero nonunit. -/
theorem exists_localization_denominator_congr_one_pow
    (P : Ideal D) [P.IsMaximal] [IsLocalization.AtPrime T P]
    (π : T) (hπ0 : π ≠ 0) (hπu : ¬ IsUnit π) (n : ℕ) (hn : 0 < n) :
    ∃ s : D, IsLocalization.Away s T ∧
      algebraMap D T s - 1 ∈ Ideal.span ({π ^ n} : Set T) :=
  exists_localization_denominator_congr_one P (π ^ n) (pow_ne_zero n hπ0)
    (fun h => hπu ((isUnit_pow_iff hn.ne').mp h))

omit [Ring.KrullDimLE 1 D] in
/-- A unit-reflecting subring containing a returned denominator is atomic.
This is the exact fixed-unit form used by the conductor cut. -/
theorem atomic_of_contains_localization_denominator
    (hD : Factorization.IsHereditarilyAtomic D) (C : Subring T)
    (hunit : ∀ x : C, IsUnit (x : T) → IsUnit x)
    (s : D) [IsLocalization.Away s T] (hs : algebraMap D T s ∈ C) :
    Factorization.IsAtomicDomain C :=
  isAtomicDomain_of_returned_denominator hD C hunit s hs
    (hunit ⟨algebraMap D T s, hs⟩ (IsLocalization.Away.algebraMap_isUnit s))

omit [Ring.KrullDimLE 1 D] in
/-- Localizing any source subring containing the fixed denominator at ambient
units gives an atomic embedded local subring. -/
theorem atomic_embeddedLocalSubring_of_contains_denominator
    (hD : Factorization.IsHereditarilyAtomic D) (C : Subring T)
    (s : D) [IsLocalization.Away s T] (hs : algebraMap D T s ∈ C) :
    Factorization.IsAtomicDomain (embeddedLocalSubring C) :=
  atomic_of_contains_localization_denominator hD (embeddedLocalSubring C)
    (embeddedLocalSubring_reflects_units C) s (le_embeddedLocalSubring C hs)

end HereditaryAtomicity
