import HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricConstants

/-! # Coordinates in the compositum with the algebraic constants -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

open Polynomial
open scoped Polynomial

attribute [local instance] Polynomial.algebra

variable (k : Type*) [Field k]

abbrev Ambient := AlgebraicClosure (LineField k)
abbrev ClosedConstants := MixedGeometricConstants.Constants (DirectionField k) (Ambient k)
abbrev GeometricField := MixedGeometricConstants.Compositum (DirectionField k) (LineField k) (Ambient k)

/-- The common vertical parameter over all algebraic constants gives the compositum
as an actual subfield of the algebraic closure of the arithmetic function field. -/
def geometricEquiv : RatFunc (ClosedConstants k) ≃+* GeometricField k :=
  MixedGeometricConstants.rationalCompositumEquiv (Ω := Ambient k) (RatFunc.X : LineField k)
    RatFunc.transcendental_X RatFunc.adjoin_X

/-- Polynomial coefficients for the geometric pencil in the literal compositum. -/
abbrev geometricAlgebra : Algebra (ClosedConstants k)[X] (GeometricField k) :=
  ((geometricEquiv k).toRingHom.comp (algebraMap (ClosedConstants k)[X] (RatFunc (ClosedConstants k)))).toAlgebra

attribute [local instance] geometricAlgebra

theorem geometricFraction : IsFractionRing (ClosedConstants k)[X] (GeometricField k) :=
  IsFractionRing.of_algEquiv (AlgEquiv.ofRingEquiv (R := (ClosedConstants k)[X])
    (f := geometricEquiv k) (fun _ => rfl))

/-- The geometric copy of the vertical coordinate coincides with its image from
the original rational function field. -/
theorem geometric_X :
    algebraMap (LineField k) (GeometricField k) RatFunc.X =
      algebraMap (ClosedConstants k)[X] (GeometricField k) X := by
  apply Subtype.ext
  change algebraMap (LineField k) (Ambient k) RatFunc.X =
    ((geometricEquiv k (algebraMap (ClosedConstants k)[X] (RatFunc (ClosedConstants k)) X)) : Ambient k)
  rw [RatFunc.algebraMap_X]
  exact (MixedGeometricConstants.rationalCompositumEquiv_X _ RatFunc.transcendental_X RatFunc.adjoin_X).symm

/-- The two inclusions agree on all three-direction constants. -/
theorem geometric_C (d : DirectionField k) :
    algebraMap (LineField k) (GeometricField k) (RatFunc.C d) =
      algebraMap (ClosedConstants k)[X] (GeometricField k) (C (algebraMap (DirectionField k) (ClosedConstants k) d)) := by
  apply Subtype.ext
  change algebraMap (LineField k) (Ambient k) (RatFunc.C d) =
    ((geometricEquiv k (algebraMap (ClosedConstants k)[X] (RatFunc (ClosedConstants k))
      (C (algebraMap (DirectionField k) (ClosedConstants k) d)))) : Ambient k)
  rw [RatFunc.algebraMap_C]
  have h := MixedGeometricConstants.rationalCompositumEquiv_constant
    (Ω := Ambient k) (RatFunc.X : LineField k) RatFunc.transcendental_X RatFunc.adjoin_X
    (algebraMap (DirectionField k) (ClosedConstants k) d)
  refine Eq.trans ?_ h.symm
  exact (IsScalarTower.algebraMap_apply (DirectionField k) (LineField k) (Ambient k) d).symm

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
