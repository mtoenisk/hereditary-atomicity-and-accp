import HereditaryAtomicity.PrimeCounterexample.MixedRationalParameters
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The four universal cubic coefficients in the marked-root model

Peeling off one polynomial variable at a time identifies the universal
coefficient ring with a subring of the iterated rational parameter field.
The first two coefficients are the independent constant and slope used for
the two-point action. The other two lie in its ground field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedGenericCoordinates

open IntermediateField MixedRationalParameters

section Extend

variable {k A L : Type*} [Field k] [Field A] [Field L] [Algebra A L] {n : ℕ}

private def extend (f : MvPolynomial (Fin n) k →+* A) (x : L) :
    MvPolynomial (Fin (n+1)) k →+* L :=
  (Polynomial.aeval x).toRingHom.comp <|
    (Polynomial.mapRingHom f).comp (MvPolynomial.finSuccEquiv k n).toRingHom

private theorem extend_injective {f : MvPolynomial (Fin n) k →+* A} (hf : Function.Injective f)
    {x : L} (hx : Transcendental A x) : Function.Injective (extend f x) :=
  (transcendental_iff_injective.mp hx).comp
    ((Polynomial.map_injective _ hf).comp (MvPolynomial.finSuccEquiv k n).injective)

private theorem extend_X_zero (f : MvPolynomial (Fin n) k →+* A) (x : L) :
    extend f x (MvPolynomial.X 0) = x := by
  simp [extend, MvPolynomial.finSuccEquiv_X_zero]

private theorem extend_X_succ (f : MvPolynomial (Fin n) k →+* A) (x : L) (j : Fin n) :
    extend f x (MvPolynomial.X j.succ) = algebraMap A L (f (MvPolynomial.X j)) := by
  simp [extend, MvPolynomial.finSuccEquiv_X_succ]

private theorem extend_C (f : MvPolynomial (Fin n) k →+* A) (x : L) (r : k) :
    extend f x (MvPolynomial.C r) = algebraMap A L (f (MvPolynomial.C r)) := by
  simp [extend, MvPolynomial.finSuccEquiv_apply]

end Extend

attribute [local instance] Polynomial.algebra

variable (k : Type*) [Field k]

abbrev HighField := RatFunc (RatFunc k)
abbrev SlopeField := secondField (HighField k)
abbrev Target := RatFunc (SlopeField k)

private def generator : secondField k := AdjoinSimple.gen k (second k)

private theorem generator_transcendental : Transcendental k (generator k) := by
  intro h
  have ht : Transcendental k (second k) :=
    Transcendental.of_tower_top k (RatFunc.transcendental_X (K := RatFunc k))
  exact ht (h.algHom (secondField k).val)

private def emptyCoordinates : MvPolynomial (Fin 0) k →+* k :=
  (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingHom

private def highCoordinates : MvPolynomial (Fin 2) k →+* HighField k :=
  extend (extend (emptyCoordinates k) (generator k)) (first k)

/-- Evaluation of the universal constant, linear, quadratic and cubic coefficients. -/
def coordinates : MvPolynomial (Fin 4) k →+* Target k :=
  extend (extend (highCoordinates k) (generator (HighField k))) RatFunc.X

theorem coordinates_injective : Function.Injective (coordinates k) :=
  extend_injective (extend_injective
    (extend_injective (extend_injective (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).injective
      (generator_transcendental k)) (transcendental_first k))
    (generator_transcendental (HighField k))) RatFunc.transcendental_X

/-- The four independent parameters evaluated in the marked-root field. -/
theorem coordinates_X_zero : coordinates k (MvPolynomial.X 0) = RatFunc.X :=
  extend_X_zero _ _

theorem coordinates_X_one : coordinates k (MvPolynomial.X 1) =
    algebraMap (SlopeField k) (Target k) (AdjoinSimple.gen (HighField k) (second (HighField k))) := by
  change coordinates k (MvPolynomial.X (0 : Fin 3).succ) = _
  rw [coordinates, extend_X_succ, extend_X_zero]
  rfl

/-- Map from the field containing the two higher coefficients to the cubic's coefficient field. -/
def highMap : HighField k →+* Target k :=
  (algebraMap (SlopeField k) (Target k)).comp (algebraMap (HighField k) (SlopeField k))

theorem coordinates_X_two : coordinates k (MvPolynomial.X 2) = highMap k (first k) := by
  change coordinates k (MvPolynomial.X (0 : Fin 2).succ.succ) = _
  rw [coordinates, extend_X_succ, extend_X_succ, highCoordinates, extend_X_zero]
  rfl

theorem coordinates_X_three : coordinates k (MvPolynomial.X 3) = highMap k (second k) := by
  change coordinates k (MvPolynomial.X (0 : Fin 1).succ.succ.succ) = _
  rw [coordinates, extend_X_succ, extend_X_succ, highCoordinates, extend_X_succ, extend_X_zero]
  rfl

theorem coordinates_C (r : k) : coordinates k (MvPolynomial.C r) =
    highMap k (algebraMap k (HighField k) r) := by
  rw [coordinates, extend_C, extend_C, highCoordinates, extend_C, extend_C]
  have he : emptyCoordinates k (MvPolynomial.C r) = r :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).commutes r
  rw [he]
  rfl

/-- The embedding of the rational function field of the universal coefficient space. -/
def fractionCoordinates : FractionRing (MvPolynomial (Fin 4) k) →+* Target k :=
  IsFractionRing.lift (coordinates_injective k)

theorem fractionCoordinates_algebraMap (p : MvPolynomial (Fin 4) k) :
    fractionCoordinates k (algebraMap _ (FractionRing (MvPolynomial (Fin 4) k)) p) =
      coordinates k p :=
  IsFractionRing.lift_algebraMap (coordinates_injective k) p

end HereditaryAtomicity.PrimeCounterexample.MixedGenericCoordinates
