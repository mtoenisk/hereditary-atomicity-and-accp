import HereditaryAtomicity.ArithmeticUnitReflection
import HereditaryAtomicity.ReturnedDenominator
import Mathlib.RingTheory.Localization.Basic

/-!
# Integral subrings generate a localization with its source

An integral extension reflects units. Consequently, adjoining any integral
coefficient subring to the source of a localization already gives the entire
localization. This proves the exact algebraic hypotheses used to specialize
the generating-subring theorem to the integral-subring statement.
-/

noncomputable section

namespace HereditaryAtomicity

universe u v w

/-- A unit-reflecting subring containing the image of the localization source
is the whole localization. -/
theorem localization_subring_eq_top_of_contains_source
    {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]
    (M : Submonoid R) [IsLocalization M T] (C : Subring T)
    (hsource : ∀ r : R, algebraMap R T r ∈ C)
    (hunit : ∀ c : C, IsUnit (c : T) → IsUnit c) : C = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M x
  have hm : IsUnit (⟨algebraMap R T m, hsource m⟩ : C) :=
    hunit _ (IsLocalization.map_units T m)
  obtain ⟨y, hy⟩ := hm.exists_right_inv
  have hyT : algebraMap R T m * (y : T) = 1 := congrArg Subtype.val hy
  have hx : x = algebraMap R T a * (y : T) := by
    calc
      x = x * (algebraMap R T m * (y : T)) := by rw [hyT, mul_one]
      _ = (x * algebraMap R T m) * (y : T) := (mul_assoc _ _ _).symm
      _ = algebraMap R T a * (y : T) := by rw [ha]
  exact hx ▸ C.mul_mem (hsource a) y.property

/-- If the localization is integral over a subring, then that subring together
with the original domain generates the entire localization. No equality of
fraction fields for the coefficient subring is assumed. -/
theorem localization_sup_eq_top_of_integral
    {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]
    (M : Submonoid R) [IsLocalization M T] (C : Subring T)
    [Algebra.IsIntegral C T] : (algebraMap R T).range ⊔ C = ⊤ := by
  let U := (algebraMap R T).range ⊔ C
  have hC : C.subtype.IsIntegral := by
    change (algebraMap C T).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hU : U.subtype.IsIntegral :=
    RingHom.IsIntegral.tower_top (Subring.inclusion (show C ≤ U from le_sup_right))
      U.subtype hC
  let : IsLocalHom U.subtype := hU.isLocalHom Subtype.val_injective
  apply localization_subring_eq_top_of_contains_source M U
  · intro r
    exact (show (algebraMap R T).range ≤ U from le_sup_left) ⟨r, rfl⟩
  · intro c hc
    exact hc.of_map U.subtype

/-- Every integral subring of a localization of a nonfield semilocal HA domain
is atomic, including nonfinite integral extensions and proper fraction
subfields. No HA assumption is made on the localization. -/
theorem atomic_of_integral_localization
    {R : Type u} {T : Type v} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing T] [IsDomain T] [Algebra R T]
    (hR : Factorization.IsHereditarilyAtomic R) (hfield : ¬ IsField R)
    (M : Submonoid R) [IsLocalization M T]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra T K] [IsScalarTower R T K]
    (hinj : Function.Injective (algebraMap T K)) (C : Subring T)
    [Algebra.IsIntegral C T] : Factorization.IsAtomicDomain C := by
  apply atomic_of_generates_localization hR hfield M K hinj C
  · exact subring_isUnit_of_integral C
  · exact localization_sup_eq_top_of_integral M C

/-- The integral-subring criterion with the canonical faithful embedding supplied by localization
in the actual source fraction field. -/
theorem atomic_of_integral_localization_canonical
    {R : Type u} {T : Type v} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing T] [IsDomain T] [Algebra R T]
    (hR : Factorization.IsHereditarilyAtomic R) (hfield : ¬ IsField R)
    (M : Submonoid R) [IsLocalization M T]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra T K] [IsScalarTower R T K] (C : Subring T)
    [Algebra.IsIntegral C T] : Factorization.IsAtomicDomain C :=
  atomic_of_integral_localization hR hfield M K
    (localization_embedding_injective M (IsFractionRing.injective R K)) C

end HereditaryAtomicity
