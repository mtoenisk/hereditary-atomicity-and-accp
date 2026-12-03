import HereditaryAtomicity.Subintegral
import HereditaryAtomicity.SemilocalSeminormalization
import HereditaryAtomicity.IdealExtensionLocalization
import HereditaryAtomicity.SemilocalBasics
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Jacobson ideals and seminormalization at maximal stalks

Localization of a Jacobson ideal is proved by prime-ideal detection, without
commuting localization with an infinite intersection of maximal ideals.
-/

noncomputable section
namespace HereditaryAtomicity

/-- For a one-dimensional domain with nonzero Jacobson radical, localization
preserves that radical whenever maximal ideals contract to maximal ideals. -/
theorem jacobson_map_eq_of_localization_of_maximal_contractions
    (B : Type*) [CommRing B] [IsDomain B] [Ring.KrullDimLE 1 B]
    (M : Submonoid B) (U : Type*) [CommRing U] [Algebra B U] [IsLocalization M U]
    (hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥)
    (hmax : ∀ Q : Ideal U, Q.IsMaximal → (Q.under B).IsMaximal) :
    (Ideal.jacobson (⊥ : Ideal B)).map (algebraMap B U) =
      Ideal.jacobson (⊥ : Ideal U) := by
  let J := Ideal.jacobson (⊥ : Ideal B)
  have hrad : (J.map (algebraMap B U)).radical = J.map (algebraMap B U) := by
    rw [← IsLocalization.map_radical M]
    rw [show J.radical = J from (Ideal.isRadical_jacobson _).radical]
  apply le_antisymm
  · apply le_sInf
    rintro Q ⟨_, hQ⟩
    rw [Ideal.map_le_iff_le_comap]
    exact sInf_le ⟨bot_le, hmax Q hQ⟩
  · rw [← hrad, Ideal.radical_eq_sInf]
    apply le_sInf
    rintro Q ⟨hJQ, hQ⟩
    let : Q.IsPrime := hQ
    have hJB : J ≤ Q.under B := (Ideal.map_le_iff_le_comap).mp hJQ
    have hQB : Q.under B ≠ ⊥ := fun heq => hJ (le_bot_iff.mp (hJB.trans heq.le))
    let : (Q.under B).IsMaximal :=
      (inferInstance : (Q.under B).IsPrime).isMaximal_of_ne_bot hQB
    have hQm : Q.IsMaximal := IsLocalization.isMaximal_of_isMaximal_under M U Q
    exact sInf_le ⟨bot_le, hQm⟩

/-- In a dimension-one integral extension, maximal ideals above an actual
nonzero maximal stalk contract to maximal ideals before localization. -/
theorem maximal_contraction_of_integral_localized_base
    (R B T U : Type*) [CommRing R] [CommRing B] [CommRing T] [CommRing U]
    [IsDomain R] [IsDomain B] [Ring.KrullDimLE 1 B]
    [Algebra R B] [FaithfulSMul R B] [Algebra R T] [Algebra R U]
    [Algebra B U] [Algebra T U] [IsScalarTower R B U] [IsScalarTower R T U]
    [Algebra.IsIntegral T U] [IsLocalRing T]
    (M : Ideal R) [M.IsMaximal] [IsLocalization.AtPrime T M] (hM : M ≠ ⊥)
    (Q : Ideal U) (hQ : Q.IsMaximal) : (Q.under B).IsMaximal := by
  let : Q.IsMaximal := hQ
  have hQT : Q.under T = IsLocalRing.maximalIdeal T :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q)
  have hQR : Q.under R = M := by
    rw [← Ideal.under_under (B := T), hQT]
    exact IsLocalization.AtPrime.under_maximalIdeal T M
  have hQB : Q.under B ≠ ⊥ := by
    intro hzero
    apply hM
    rw [← hQR, ← Ideal.under_under (B := B), hzero]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R B)
  exact (inferInstance : (Q.under B).IsPrime).isMaximal_of_ne_bot hQB

/-- Jacobson ideals commute with localization above a nonzero maximal ideal
of the base, including integral extensions with infinitely many maximal ideals. -/
theorem jacobson_map_eq_at_maximal_stalk
    (R B T U : Type*) [CommRing R] [CommRing B] [CommRing T] [CommRing U]
    [IsDomain R] [IsDomain B] [Ring.KrullDimLE 1 B]
    [Algebra R B] [FaithfulSMul R B] [Algebra R T] [Algebra R U]
    [Algebra B U] [Algebra T U] [IsScalarTower R B U] [IsScalarTower R T U]
    [Algebra.IsIntegral T U] [IsLocalRing T]
    (M : Ideal R) [M.IsMaximal] [IsLocalization.AtPrime T M]
    [IsLocalization (M.primeCompl.map (algebraMap R B)) U]
    (hM : M ≠ ⊥) (hJ : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥) :
    (Ideal.jacobson (⊥ : Ideal B)).map (algebraMap B U) =
      Ideal.jacobson (⊥ : Ideal U) :=
  jacobson_map_eq_of_localization_of_maximal_contractions B
    (M.primeCompl.map (algebraMap R B)) U hJ
    (maximal_contraction_of_integral_localized_base R B T U M hM)

/-- Integral extensions carry the source Jacobson ideal into the target
Jacobson ideal, since maximal ideals contract to maximal ideals. -/
theorem map_jacobson_le_of_integral
    {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B) (hf : f.IsIntegral) :
    (Ideal.jacobson (⊥ : Ideal R)).map f ≤ Ideal.jacobson (⊥ : Ideal B) := by
  apply le_sInf
  rintro Q ⟨_, hQ⟩
  let : Q.IsMaximal := hQ
  rw [Ideal.map_le_iff_le_comap]
  exact sInf_le ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf Q⟩

/-- A nonzero Jacobson ideal remains nonzero in an injective integral extension. -/
theorem jacobson_ne_bot_of_integral_injective
    {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B)
    (hf : f.IsIntegral) (hinj : Function.Injective f)
    (hJ : Ideal.jacobson (⊥ : Ideal R) ≠ ⊥) :
    Ideal.jacobson (⊥ : Ideal B) ≠ ⊥ := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  intro heq
  have hfr := map_jacobson_le_of_integral f hf (Ideal.mem_map_of_mem f hr)
  have hf0 : f r = 0 := by simpa [heq] using hfr
  exact hr0 (hinj (hf0.trans (map_zero f).symm))

section SeminormalLocalization

variable (R B T U K : Type*) [CommRing R] [CommRing B] [CommRing T] [CommRing U]
    [IsDomain R] [IsDomain B] [IsDomain T] [IsDomain U] [Field K]
    [Ring.KrullDimLE 1 R] [Ring.KrullDimLE 1 T] [Finite (MaximalSpectrum R)]
    [IsLocalRing T]
    [Algebra R B] [Algebra R T] [Algebra R U] [Algebra B U] [Algebra T U]
    [IsScalarTower R B U] [IsScalarTower R T U]
    [Algebra.IsIntegral R B] [Algebra.IsIntegral T U]
    [Algebra R K] [Algebra B K] [IsScalarTower R B K] [IsFractionRing R K]
    [FaithfulSMul B K]
    [Algebra T K] [Algebra U K] [IsScalarTower T U K] [IsFractionRing T K]
    [FaithfulSMul U K]
    (M : Submonoid R) [IsLocalization M T]
    [IsLocalization (Algebra.algebraMapSubmonoid B M) U]

include K in
/-- When the actual Jacobson ideals correspond, localization commutes with the
true subintegral closures. The displayed map is an algebra map of actual rings. -/
theorem seminormalization_isLocalization_of_jacobson_map
    (hJ : (Ideal.jacobson (⊥ : Ideal B)).map (algebraMap B U) =
      Ideal.jacobson (⊥ : Ideal U)) :
    ∃ f : seminormalization R B →ₐ[R] seminormalization T U,
      let : Algebra (seminormalization R B) (seminormalization T U) := f.toAlgebra
      IsLocalization (Algebra.algebraMapSubmonoid (seminormalization R B) M)
        (seminormalization T U) := by
  rw [semilocal_seminormalization_eq_jacobsonExtension R K,
    seminormalization_eq_jacobsonExtension T K]
  have aux (J : Ideal U)
      (heq : (Ideal.jacobson (⊥ : Ideal B)).map (algebraMap B U) = J) :
      ∃ f : idealExtension R (Ideal.jacobson (⊥ : Ideal B)) →ₐ[R] idealExtension T J,
        let : Algebra (idealExtension R (Ideal.jacobson (⊥ : Ideal B)))
            (idealExtension T J) := f.toAlgebra
        IsLocalization (Algebra.algebraMapSubmonoid
          (idealExtension R (Ideal.jacobson (⊥ : Ideal B))) M) (idealExtension T J) := by
    subst J
    exact ⟨idealExtensionLocalizationMap R B T U _,
      idealExtensionLocalization_isLocalization R B T U M _⟩
  exact aux _ hJ

include K M in
/-- Module-finite actual seminormalization passes to a localized base when the
Jacobson ideals correspond. No finiteness of the normalization is assumed. -/
theorem finite_seminormalization_localization_of_jacobson_map
    [Module.Finite R (seminormalization R B)]
    (hJ : (Ideal.jacobson (⊥ : Ideal B)).map (algebraMap B U) =
      Ideal.jacobson (⊥ : Ideal U)) : Module.Finite T (seminormalization T U) := by
  let : Module.Finite R (jacobsonExtension R (B := B)) :=
    (semilocal_finite_seminormalization_iff R K).mp inferInstance
  rw [seminormalization_eq_jacobsonExtension T K]
  change Module.Finite T (idealExtension T (Ideal.jacobson (⊥ : Ideal U)))
  rw [← hJ]
  exact finite_idealExtension_localization R B T U M _

end SeminormalLocalization

end HereditaryAtomicity
