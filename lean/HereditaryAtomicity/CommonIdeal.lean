import HereditaryAtomicity.ArithmeticResidues
import HereditaryAtomicity.IntegralSubringTransfer
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Integral subrings containing arithmetic common ideals

An idempotent power modulo an ideal gives an explicit monic equation over every
subring containing that ideal. No finiteness of the whole quotient is assumed.
-/

noncomputable section

namespace HereditaryAtomicity

/-- A subring containing an ideal is an integral base whenever each quotient
element has an idempotent positive power. -/
theorem isIntegral_of_commonIdeal_idempotent_powers
    {R : Type*} [CommRing R] (C : Subring R) (I : Ideal R)
    (hIC : ∀ z : R, z ∈ I → z ∈ C)
    (hpowers : ∀ x : R, ∃ n : ℕ, 0 < n ∧
      IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n)) :
    Algebra.IsIntegral C R := by
  nontriviality R
  constructor
  intro x
  obtain ⟨n, hn, he⟩ := hpowers x
  have hc : x ^ n * x ^ n - x ^ n ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_sub, map_mul, map_pow, sub_eq_zero, IsIdempotentElem] using he
  let c : C := ⟨x ^ n * x ^ n - x ^ n, hIC _ hc⟩
  apply IsIntegral.of_pow hn
  refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C c), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_add, Polynomial.eval₂_C]
    change (x ^ n) ^ 2 - (x ^ n + (x ^ n * x ^ n - x ^ n)) = 0
    ring

/-- Every subring containing a nonzero ideal of an actual arithmetic overring
is an integral base. No HA assumption is made about the overring. -/
theorem semilocal_isIntegral_of_commonIdeal
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    (E : Subring K) (hDE : ∀ d : D, algebraMap D K d ∈ E)
    (C : Subring E) (I : Ideal E) (hI : I ≠ ⊥)
    (hIC : ∀ z : E, z ∈ I → z ∈ C) : Algebra.IsIntegral C E :=
  isIntegral_of_commonIdeal_idempotent_powers C I hIC
    (quotient_exists_positive_idempotent_power_of_semilocal_ha hD hfield K E hDE I hI)

/-- Common-ideal integrality for a faithfully embedded arithmetic overring algebra. -/
theorem semilocal_isIntegral_of_commonIdeal_algebra
    {D T : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [CommRing T] [Algebra D T]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra T K] [IsScalarTower D T K]
    (hinj : Function.Injective (algebraMap T K))
    (C : Subring T) (I : Ideal T) (hI : I ≠ ⊥)
    (hIC : ∀ z : T, z ∈ I → z ∈ C) : Algebra.IsIntegral C T :=
  isIntegral_of_commonIdeal_idempotent_powers C I hIC
    (quotient_exists_positive_idempotent_power_of_semilocal_ha_algebra hD hfield K hinj I hI)

/-- The actual prime-localization common-ideal integrality conclusion. -/
theorem semilocal_isIntegral_of_commonIdeal_atPrime
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (P : Ideal D) [P.IsPrime]
    (C : Subring (Localization.AtPrime P)) (I : Ideal (Localization.AtPrime P))
    (hI : I ≠ ⊥) (hIC : ∀ z : Localization.AtPrime P, z ∈ I → z ∈ C) :
    Algebra.IsIntegral C (Localization.AtPrime P) :=
  semilocal_isIntegral_of_commonIdeal_algebra hD hfield (FractionRing D)
    (IsFractionRing.injective (Localization.AtPrime P) (FractionRing D)) C I hI hIC

/-- Every subring containing a nonzero ideal of an actual localization of a
nonfield semilocal HA domain is atomic. No hereditary atomicity of the target
localization or finite normalization is assumed. -/
theorem atomic_of_commonIdeal_localization
    {D T : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [CommRing T] [IsDomain T] [Algebra D T]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (M : Submonoid D) [IsLocalization M T]
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra T K] [IsScalarTower D T K]
    (hinj : Function.Injective (algebraMap T K))
    (C : Subring T) (I : Ideal T) (hI : I ≠ ⊥)
    (hIC : ∀ z : T, z ∈ I → z ∈ C) : Factorization.IsAtomicDomain C := by
  let : Algebra.IsIntegral C T :=
    semilocal_isIntegral_of_commonIdeal_algebra hD hfield K hinj C I hI hIC
  exact atomic_of_integral_localization hD hfield M K hinj C

/-- In particular, all subrings containing a nonzero ideal of an actual prime
localization are atomic. This includes the maximal-localization statement
the common-ideal criterion with its canonical fraction field and localization maps. -/
theorem atomic_of_commonIdeal_atPrime
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (P : Ideal D) [P.IsPrime]
    (C : Subring (Localization.AtPrime P)) (I : Ideal (Localization.AtPrime P))
    (hI : I ≠ ⊥) (hIC : ∀ z : Localization.AtPrime P, z ∈ I → z ∈ C) :
    Factorization.IsAtomicDomain C :=
  atomic_of_commonIdeal_localization hD hfield P.primeCompl (FractionRing D)
    (IsFractionRing.injective (Localization.AtPrime P) (FractionRing D)) C I hI hIC

/-- The common-ideal localization theorem including field sources. In the field
case the localization map is an actual equivalence, so HA transfers directly. -/
theorem semilocal_atomic_of_commonIdeal_localization
    {D T : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [CommRing T] [IsDomain T] [Algebra D T]
    (hD : Factorization.IsHereditarilyAtomic D)
    (M : Submonoid D) [IsLocalization M T]
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra T K] [IsScalarTower D T K]
    (C : Subring T) (I : Ideal T) (hI : I ≠ ⊥)
    (hIC : ∀ z : T, z ∈ I → z ∈ C) : Factorization.IsAtomicDomain C := by
  classical
  have hinj : Function.Injective (algebraMap T K) :=
    localization_embedding_injective M (IsFractionRing.injective D K)
  by_cases hfield : IsField D
  · have hM : (0 : D) ∉ M := by
      intro h
      have hu := IsLocalization.map_units T (⟨0, h⟩ : M)
      simp at hu
    let e : D ≃+* T := RingEquiv.ofBijective (algebraMap D T)
      (hfield.localization_map_bijective hM)
    exact (hD.of_injective e.symm.toRingHom e.symm.injective).subring C |>.isAtomicDomain
  · exact atomic_of_commonIdeal_localization hD hfield M K hinj C I hI hIC

/-- The common-ideal criterion for prime localizations, including field sources and hence
all maximal localizations, with no auxiliary arithmetic or embedding premise. -/
theorem atomic_of_common_ideal
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D)
    (P : Ideal D) [P.IsPrime]
    (C : Subring (Localization.AtPrime P)) (I : Ideal (Localization.AtPrime P))
    (hI : I ≠ ⊥) (hIC : ∀ z : Localization.AtPrime P, z ∈ I → z ∈ C) :
    Factorization.IsAtomicDomain C :=
  semilocal_atomic_of_commonIdeal_localization hD P.primeCompl (FractionRing D) C I hI hIC

end HereditaryAtomicity
