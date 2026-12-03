import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Coefficient fields of the universal cubic and the generic vertical line

We group the three nonconstant coefficients into the constant field and regard
the constant coefficient as the vertical parameter. Localizing the coefficient
domain before taking rational functions leaves the same fraction field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

open Polynomial
open scoped Polynomial nonZeroDivisors

attribute [local instance] Polynomial.algebra

section Coefficients

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Map a polynomial with domain coefficients into the rational function field of their fractions. -/
def coefficientMap : R[X] →+* RatFunc (FractionRing R) :=
  (algebraMap (FractionRing R)[X] (RatFunc (FractionRing R))).comp
    (mapRingHom (algebraMap R (FractionRing R)))

private abbrev coefficientAlgebra : Algebra R[X] (RatFunc (FractionRing R)) :=
  (coefficientMap R).toAlgebra

attribute [local instance] coefficientAlgebra

private theorem isFractionPolynomial : IsFractionRing R[X] (RatFunc (FractionRing R)) := by
  let K := FractionRing R
  let M : Submonoid R[X] := (nonZeroDivisors R).map C
  let : IsLocalization M K[X] := Polynomial.isLocalization (nonZeroDivisors R) K
  let : SMul K[X] (RatFunc K) := (inferInstance : Algebra K[X] (RatFunc K)).toSMul
  let : SMul R[X] (RatFunc K) := (coefficientAlgebra R).toSMul
  let : IsScalarTower R[X] K[X] (RatFunc K) := IsScalarTower.of_algebraMap_eq (R := R[X]) (S := K[X]) (A := RatFunc K) fun _ => rfl
  have hinj : Function.Injective (algebraMap R[X] K[X]) :=
    Polynomial.map_injective _ (IsFractionRing.injective R K)
  have he : (nonZeroDivisors K[X]).comap (algebraMap R[X] K[X]) = nonZeroDivisors R[X] := by
    ext p
    simp only [Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero,
      map_ne_zero_iff _ hinj]
  rw [IsFractionRing, ← he]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units
    M (nonZeroDivisors K[X]) (RatFunc K) (fun _ hu => hu.mem_nonZeroDivisors)

end Coefficients

variable (k : Type*) [Field k]

abbrev Coefficients := MvPolynomial (Fin 3) k
abbrev DirectionField := FractionRing (Coefficients k)
abbrev UniversalField := FractionRing (MvPolynomial (Fin 4) k)
abbrev LineField := RatFunc (DirectionField k)

/-- Reordering the polynomial coefficient rings induces the actual function-field isomorphism. -/
def fieldEquiv : UniversalField k ≃+* LineField k :=
  let := coefficientAlgebra (Coefficients k)
  have := isFractionPolynomial (Coefficients k)
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.finSuccEquiv k 3).toRingEquiv

/-- Polynomial substitution for arbitrary universal equations. -/
theorem fieldEquiv_polynomial (p : MvPolynomial (Fin 4) k) :
    fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) p) =
      coefficientMap (Coefficients k) (MvPolynomial.finSuccEquiv k 3 p) := by
  let := coefficientAlgebra (Coefficients k)
  have := isFractionPolynomial (Coefficients k)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (MvPolynomial.finSuccEquiv k 3).toRingEquiv p

/-- The constant cubic coefficient is the vertical variable. -/
theorem fieldEquiv_X_zero :
    fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.X 0)) = RatFunc.X := by
  rw [fieldEquiv_polynomial, MvPolynomial.finSuccEquiv_X_zero]
  simp [coefficientMap]

/-- The three independent nonconstant coefficients of the generic vertical line. -/
def direction (i : Fin 3) : DirectionField k :=
  algebraMap (Coefficients k) (DirectionField k) (MvPolynomial.X i)

theorem fieldEquiv_X_succ (i : Fin 3) :
    fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.X i.succ)) =
      RatFunc.C (direction k i) := by
  rw [fieldEquiv_polynomial, MvPolynomial.finSuccEquiv_X_succ]
  simp [coefficientMap,direction]

theorem direction_independent : AlgebraicIndependent k (direction k) :=
  (IsTranscendenceBasis.mvPolynomial (Fin 3) k).1.map'
    (f := IsScalarTower.toAlgHom k (Coefficients k) (DirectionField k))
    (IsFractionRing.injective (Coefficients k) (DirectionField k))

/-- The inclusion of the original constants through the three direction parameters. -/
def constants : k →+* LineField k :=
  RatFunc.C.comp ((algebraMap (Coefficients k) (DirectionField k)).comp MvPolynomial.C)

theorem fieldEquiv_C (c : k) :
    fieldEquiv k (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k) (MvPolynomial.C c)) = constants k c := by
  rw [fieldEquiv_polynomial]
  simp [MvPolynomial.finSuccEquiv_apply,coefficientMap,constants]

/-- Under the coordinate-field equivalence each universal tagged polynomial is
the section on the common line with three independent fixed coefficients. -/
theorem universalTagged_map {J : Type*} [Fintype J] (e w : k) (h : J → k) (slot : J → ℕ)
    (m n : ℕ) :
    (((MixedTangentLineMap.universalTagged e w h slot m n).map (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k))).map
      (fieldEquiv k).toRingHom) =
      ((MixedSpecialization.taggedGraph e w h slot m n).map (mapRingHom (constants k))).eval
        (MixedOrdinary.cubic RatFunc.X (RatFunc.C (direction k 0)) (RatFunc.C (direction k 1))
          (RatFunc.C (direction k 2))) := by
  let φ := (fieldEquiv k).toRingHom.comp (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k))
  have hc : φ.comp MvPolynomial.C = constants k := RingHom.ext (fieldEquiv_C k)
  rw [Polynomial.map_map, MixedTangentLineMap.universalTagged_map, hc]
  exact congrArg ((MixedSpecialization.taggedGraph e w h slot m n).map
    (mapRingHom (constants k))).eval (by
      change MixedOrdinary.cubic (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
        (φ (MvPolynomial.X 2)) (φ (MvPolynomial.X 3)) = _
      rw [show φ (MvPolynomial.X 0) = RatFunc.X from fieldEquiv_X_zero k,
        show φ (MvPolynomial.X 1) = RatFunc.C (direction k 0) from fieldEquiv_X_succ k 0,
        show φ (MvPolynomial.X 2) = RatFunc.C (direction k 1) from fieldEquiv_X_succ k 1,
        show φ (MvPolynomial.X 3) = RatFunc.C (direction k 2) from fieldEquiv_X_succ k 2])


end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
