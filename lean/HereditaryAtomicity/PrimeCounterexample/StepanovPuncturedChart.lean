import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # The punctured affine chart of a normal curve

Suppose the normal affine algebra A is integral over the localization of R
at t, and K is its fraction field. The normalization of R in K embeds in A.
The image contains a multiple of each element of A by a power of t.
Consequently geometric points restrict injectively to the finite chart,
and points of that chart extend precisely when t has invertible image.
-/

namespace HereditaryAtomicity.PrimeCounterexample.StepanovPuncturedChart

noncomputable section

variable (R A K : Type*) [CommRing R] [CommRing A] [Field K]
  [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] [IsFractionRing A K]
  [IsIntegrallyClosed A]

/-- Integral elements of the function field already lie in the normal
affine chart whenever the base ring maps into that chart. -/
def integralElementsEquiv : integralClosure R A ≃ₐ[R] integralClosure R K := by
  let j := IsScalarTower.toAlgHom R A K
  apply AlgEquiv.ofBijective j.mapIntegralClosure
  constructor
  · intro x y h
    exact Subtype.ext ((IsFractionRing.injective A K) (congrArg Subtype.val h))
  · intro x
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := A)
      (IsIntegral.tower_top (A := A) x.property)
    have hin : IsIntegral R a := (isIntegral_algHom_iff j (IsFractionRing.injective A K)).mp
      (show IsIntegral R (algebraMap A K a) from ha ▸ x.property)
    exact ⟨⟨a, hin⟩, Subtype.ext ha⟩

/-- Restriction of the inclusion of integral elements in the common field. -/
def normalizationMap : integralClosure R K →ₐ[R] A :=
  (integralClosure R A).val.comp (integralElementsEquiv R A K).symm.toAlgHom

theorem algebraMap_normalizationMap (x : integralClosure R K) :
    algebraMap A K (normalizationMap R A K x) = (x : K) := by
  exact congrArg Subtype.val ((integralElementsEquiv R A K).apply_symm_apply x)

theorem normalizationMap_injective : Function.Injective (normalizationMap R A K) := by
  intro x y h
  apply Subtype.ext
  rw [← algebraMap_normalizationMap R A K x, ← algebraMap_normalizationMap R A K y, h]

variable {R A K} (Rₜ : Type*) [CommRing Rₜ] [Algebra R Rₜ] [Algebra Rₜ A]
    [htower : IsScalarTower R Rₜ A] (t : R) [hlocal : IsLocalization.Away t Rₜ] [hint : Algebra.IsIntegral Rₜ A]

include htower hlocal hint

/-- A power of t clears the denominators of any integral element of the
punctured chart. The numerator belongs to the actual normalization in K. -/
theorem exists_clear (K : Type*) [Field K] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
    [IsFractionRing A K] (a : A) :
    ∃ (n : ℕ) (b : integralClosure R K),
      a * (algebraMap R A t)^n = normalizationMap R A K b := by
  obtain ⟨⟨_, n, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := Rₜ) (.powers t) a (Algebra.IsIntegral.isIntegral (R := Rₜ) a)
  have hi : IsIntegral R (a * (algebraMap R A t)^n) := by
    simpa only [Submonoid.smul_def, Algebra.smul_def, map_pow, mul_comm] using h
  let b := (integralElementsEquiv R A K) ⟨_,hi⟩
  exact ⟨n, b, (IsFractionRing.injective A K) (by
    rw [algebraMap_normalizationMap]
    rfl)⟩

variable (A K)

/-- The normal affine chart is the localization of the full finite chart
in the function field away from the same base element. -/
theorem isLocalization_away :
    let := (normalizationMap R A K).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap R (integralClosure R K) t) A := by
  let := (normalizationMap R A K).toRingHom.toAlgebra
  have h : algebraMap (integralClosure R K) A (algebraMap R _ t) = algebraMap R A t :=
    (normalizationMap R A K).commutes t
  apply IsLocalization.Away.mk
  · rw [h, IsScalarTower.algebraMap_apply R Rₜ A]
    exact (IsLocalization.Away.algebraMap_isUnit t).map (algebraMap Rₜ A)
  · intro a
    rw [h]
    exact exists_clear (Rₜ := Rₜ) (t := t) K a
  · intro a b hab
    exact ⟨0, by rw [normalizationMap_injective R A K hab]⟩

/-- Two geometric points of the normal punctured chart agree as soon as
they agree on the normalization of the unpunctured chart. -/
theorem point_restriction_injective (Ω : Type*) [CommRing Ω] :
    Function.Injective fun f : A →+* Ω => f.comp (normalizationMap R A K).toRingHom := by
  let := (normalizationMap R A K).toRingHom.toAlgebra
  let := isLocalization_away (Rₜ := Rₜ) (t := t) (A := A) (K := K)
  intro f g h
  exact IsLocalization.ringHom_ext (.powers (algebraMap R (integralClosure R K) t)) h

/-- The image of restriction on points is the complement of the zero fibre.
In a field the unit condition is equivalent to being nonzero. -/
theorem range_restriction (Ω : Type*) [CommRing Ω] :
    Set.range (fun f : A →+* Ω => f.comp (normalizationMap R A K).toRingHom) =
      {f : integralClosure R K →+* Ω | IsUnit (f (algebraMap R _ t))} := by
  let := (normalizationMap R A K).toRingHom.toAlgebra
  let := isLocalization_away (Rₜ := Rₜ) (t := t) (A := A) (K := K)
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (IsLocalization.Away.algebraMap_isUnit (S := A) (algebraMap R (integralClosure R K) t)).map g
  · intro hf
    exact ⟨IsLocalization.Away.lift (S := A) (algebraMap R (integralClosure R K) t) hf,
      IsLocalization.Away.lift_comp (algebraMap R (integralClosure R K) t) hf⟩

end
end HereditaryAtomicity.PrimeCounterexample.StepanovPuncturedChart
