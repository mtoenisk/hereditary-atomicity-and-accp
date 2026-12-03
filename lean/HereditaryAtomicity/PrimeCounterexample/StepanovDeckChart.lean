import HereditaryAtomicity.PrimeCounterexample.StepanovBasic
import HereditaryAtomicity.ThirdParty.RiemannRoch.FunctionField.Divisor

/-! # Coordinate places under function-field automorphisms -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovDeck

open IsDedekindDomain FunctionField FunctionField.Chart Polynomial
open scoped WithZero RatFunc Polynomial

section Chart

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

theorem chartPrime_intValuation (s : A ≃+* A) (P : HeightOneSpectrum A) (a : A) :
    (HeightOneSpectrum.equivOfRingEquiv s P).intValuation (s a) = P.intValuation a := by
  by_cases h : a = 0
  · simp [h]
  have ha : s a ≠ 0 := (map_ne_zero_iff _ s.injective).mpr h
  have hb (n : ℕ) :
      (HeightOneSpectrum.equivOfRingEquiv s P).intValuation (s a) ≤ WithZero.exp (-(n : ℤ)) ↔
      P.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem]
    change s a ∈ (P.asIdeal.comap s.symm) ^ n ↔ _
    rw [Ideal.comap_symm]
    rw [← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h]
  simp only [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h, WithZero.exp_le_exp,
    neg_le_neg_iff, Nat.cast_le] at hb
  congr 2
  exact_mod_cast le_antisymm ((hb _).mp le_rfl) ((hb _).mpr le_rfl)

/-- Normalization on the fraction field is independent of the presentation
of an element as a quotient. -/
theorem chartPrime_valuation {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (s : A ≃+* A) (τ : K ≃+* K) (hτ : ∀ a : A, τ (algebraMap A K a) = algebraMap A K (s a))
    (P : HeightOneSpectrum A) (y : K) :
    (HeightOneSpectrum.equivOfRingEquiv s P).valuation K (τ y) = P.valuation K y := by
  obtain ⟨a,b,_, h⟩ := IsFractionRing.div_surjective A y
  rw [← h, map_div₀, hτ, hτ, map_div₀, map_div₀]
  simp only [HeightOneSpectrum.valuation_of_algebraMap, chartPrime_intValuation]

omit [IsDedekindDomain A] in
theorem chartPrime_degree {k : Type*} [Field k] [Algebra k A] (s : A ≃ₐ[k] A)
    (P : HeightOneSpectrum A) :
    Module.finrank k (A ⧸ (HeightOneSpectrum.equivOfRingEquiv s.toRingEquiv P).asIdeal) =
      Module.finrank k (A ⧸ P.asIdeal) :=
  (Ideal.quotientEquivAlg P.asIdeal _ s (Ideal.comap_symm s.toRingEquiv)).toLinearEquiv.finrank_eq.symm

end Chart

variable (k K : Type*) [Field k] [Field K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance chartRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Finite and infinite primes are transported in their own affine charts. -/
def placeEquiv (σ : K ≃ₐ[k⟮X⟯] K) : PlaceA k K ≃ PlaceA k K :=
  Equiv.sumCongr (HeightOneSpectrum.equivOfRingEquiv (σ.restrictScalars k[X]).mapIntegralClosure.toRingEquiv)
    (HeightOneSpectrum.equivOfRingEquiv (σ.restrictScalars (inftyValuationSubring k)).mapIntegralClosure.toRingEquiv)

omit [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem placeEquiv_degree (σ : K ≃ₐ[k⟮X⟯] K) (P : PlaceA k K) :
    placeDegree k K (placeEquiv k K σ P) = placeDegree k K P := by
  cases P with
  | inl P =>
    let e : ringOfIntegers k K ≃ₐ[k[X]] ringOfIntegers k K :=
      (σ.restrictScalars k[X]).mapIntegralClosure
    exact chartPrime_degree (e.restrictScalars k) P
  | inr P =>
    let e : infiniteIntegers k K ≃ₐ[inftyValuationSubring k] infiniteIntegers k K :=
      (σ.restrictScalars (inftyValuationSubring k)).mapIntegralClosure
    exact chartPrime_degree (e.restrictScalars k) P

theorem placeEquiv_valuation (σ : K ≃ₐ[k⟮X⟯] K) (P : PlaceA k K) (a : K) :
    placeValuation k K (placeEquiv k K σ P) (σ a) = placeValuation k K P a := by
  cases P with
  | inl P => exact chartPrime_valuation _ σ.toRingEquiv (fun _ => rfl) P a
  | inr P => exact chartPrime_valuation _ σ.toRingEquiv (fun _ => rfl) P a

end HereditaryAtomicity.PrimeCounterexample.StepanovDeck
