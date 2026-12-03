import HereditaryAtomicity.PrimeCounterexample.InterleavedSignedDescent
import HereditaryAtomicity.PrimeCounterexample.CurveModelDivisor

/-! # Normalized curve estimates for divisors in the singular ordinary order -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryBasisSize
open FunctionField FunctionField.Chart CharTwoCounterexample SmallDivisorDescent
open scoped Polynomial RatFunc TensorProduct WithZero

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (inj : Function.Injective (algebraMap A B))
    (e w : A) (F : A[X]) {m n : ℕ}
local notation "e₁" => algebraMap A B e
local notation "w₁" => algebraMap A B w
local notation "F₁" => Polynomial.map (algebraMap A B) F
local notation "C" => Ring e₁ w₁ F₁ m n
local notation "β" => baseChangeEquiv B e w F m n
local notation "y₁" => ratio e₁ w₁ F₁ m n
local notation "x₁" => endpoint e₁ w₁ F₁ m n

variable (k : Type*) [Field k] [Algebra k[X] B] [Module.Finite k[X] B] [FaithfulSMul k[X] B]
    {E : Type*} [Field E] [Algebra k[X] E] [Algebra k⟮X⟯ E] [IsScalarTower k[X] k⟮X⟯ E]
    [_root_.FunctionField k E] [Algebra.IsSeparable k⟮X⟯ E]

include inj in
/-- The old divisor belongs to the raw affine order. The finite norm
budget can grow with the stage. A switched prime can subsequently give
a single exponent bound for all these raw factorizations. -/
theorem ordinary_raw_descent_from_curve
    [IsDedekindDomain (Ring (algebraMap A B e) (algebraMap A B w) (F.map (algebraMap A B)) m n)]
    [Algebra C E] [IsFractionRing C E] [IsScalarTower k[X] C E]
    (hm : 0 < m) (he : e ≠ 0) (hu : ¬ IsUnit e₁) (hF : F.natDegree < n)
    (P : OnePole.RationalInfinity k E) (f : A) (hf : f ≠ 0)
    (g : Ring e w F m n) (hg : g ∣ algebraMap A _ f) (R : ℕ) (hRn : R ≤ n) :
    let v := (placeValuation k E (.inr P.point)).comap (algebraMap C E)
    PoleClasses (A := B) v x₁ y₁ m n →
    ((m+n : ℕ) : ℝ) * (v y₁).log = (m : ℝ) * (v (algebraMap B C e₁)).log →
    (v (β (1 ⊗ₜ[A] g))).log < (v x₁).log →
    2*m*R ≤ m+n →
    (2 : ℝ) * (v (algebraMap B C (algebraMap A B f))).log < m * ((v (algebraMap B C e₁)).log : ℝ) →
    (∀ J : HeightOneSpectrum B, algebraMap A B f ∈ J.asIdeal → (J.asIdeal.map (algebraMap B C)).IsRadical) →
    (∀ J : HeightOneSpectrum B, algebraMap A B f ∈ J.asIdeal → ord J (algebraMap A B f) ≤ R) →
    ∃ (b : A) (a : ℕ), b ∣ f ∧ g = algebraMap A _ b * ratio e w F m n ^ a := by
  intro v classes balance small room growth reduced orders
  let u : Ring e w F m n →ₐ[A] B ⊗[A] Ring e w F m n := Algebra.TensorProduct.includeRight
  have mapf : β (u (algebraMap A _ f)) = algebraMap B C (algebraMap A B f) := by
    rw [u.commutes,IsScalarTower.algebraMap_apply A B (B ⊗[A] Ring e w F m n)]
    exact (β).commutes _
  have div := map_dvd β (map_dvd u hg)
  rw [mapf] at div
  obtain ⟨s,a,_,ha,shape⟩ := CurveDivisorSupport.ordinary_descent k e₁ w₁ F₁ hm
    ((map_ne_zero_iff _ inj).mpr he) hu (natDegree_map_le.trans_lt hF) P classes balance
    ((map_ne_zero_iff _ inj).mpr hf) div small room growth reduced orders
  obtain ⟨b,_,hb,raw⟩ := raw_factor_of_normalized_ratio_power inj e w F he hm hF f g hg s a
    (ha.trans hRn) shape
  exact ⟨b,a,hb,raw⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
