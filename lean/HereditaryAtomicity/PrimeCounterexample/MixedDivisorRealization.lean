import HereditaryAtomicity.PrimeCounterexample.MixedSizeTower

/-! # Transport of mixed divisor descent to an embedded affine realization -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

open MixedDivisorDegree MixedPrincipalSize
open scoped nonZeroDivisors

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {ι k B C : Type*} [Field k] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra (Seed ι k) B] [Algebra (Seed ι k) C]
    [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B] [Module.Finite (Seed ι k) C]
    [FaithfulSMul (Seed ι k) C]

local notation "S" => Seed ι k

/-- Seed-normalized size agrees on isomorphic affine models, including at zero. -/
theorem size_equiv (η : B ≃ₐ[S] C) (z : B) :
    size (ι := ι) (k := k) C (η z) = size (ι := ι) (k := k) B z := by
  let : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
  let : FiniteDimensional (FractionRing S) (FractionRing C) := .of_isLocalization S C S⁰
  let E := IsFractionRing.fieldEquivOfAlgEquiv (FractionRing S) (FractionRing B) (FractionRing C) η
  unfold size
  rw [Algebra.intNorm_map_algEquiv, E.toLinearEquiv.finrank_eq]

variable {A : Type*} [CommRing A] [Algebra (Seed ι k) A] [Algebra A B] [Algebra A C]
    [IsScalarTower (Seed ι k) A B] [IsScalarTower (Seed ι k) A C]

/-- An old-base-fixing realization carries the normalized cutoff and its
bounded ratio factorization to the actual embedded successor. -/
theorem descend_in_model (η : B ≃ₐ[A] C) (f : A) (x y : B) (R : ℕ)
    (step : ∀ g : B, g ∣ algebraMap A B f → size (ι := ι) (k := k) B g < size (ι := ι) (k := k) B x →
      ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = y^a * algebraMap A B b)
    {g : C} (hg : g ∣ algebraMap A C f) (hsmall : size (ι := ι) (k := k) C g < size (ι := ι) (k := k) C (η x)) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = (η y)^a * algebraMap A C b := by
  have hdiv : η.symm g ∣ algebraMap A B f := by simpa only [η.symm.commutes] using map_dvd η.symm hg
  have hcut : size (ι := ι) (k := k) B (η.symm g) < size (ι := ι) (k := k) B x := by
    rw [← size_equiv (η.restrictScalars S) (η.symm g), ← size_equiv (η.restrictScalars S) x]
    simpa only [AlgEquiv.restrictScalars_apply, η.apply_symm_apply] using hsmall
  obtain ⟨b,a,hb,ha,h⟩ := step _ hdiv hcut
  exact ⟨b,a,hb,ha,by simpa only [η.apply_symm_apply, map_mul, map_pow, η.commutes] using congrArg η h⟩

end
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess
