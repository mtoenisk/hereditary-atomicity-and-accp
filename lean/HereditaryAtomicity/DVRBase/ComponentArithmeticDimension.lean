import HereditaryAtomicity.SemilocalDimension
import HereditaryAtomicity.CharP.FunctionField

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A nonzero nonunit in a domain algebra over a field is transcendental. -/
theorem transcendental_of_nonzero_nonunit
    (k : Type*) [Field k] {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    {π : R} (hπ : π ≠ 0) (hunit : ¬ IsUnit π) : Transcendental k π :=
  fun h => hunit (h.isIntegral.isUnit hπ)

/-- A transcendence-degree-one fraction field forces dimension at most one
on any domain algebra over its coefficient field. -/
theorem dimensionLE_one_of_trdeg_one_nonunit
    (k : Type*) [Field k] (R : Type*) [CommRing R] [IsDomain R] [Algebra k R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k K] [IsScalarTower k R K]
    (htr : Algebra.trdeg k K = 1) (π : R) (hπ : π ≠ 0) (hunit : ¬ IsUnit π) :
    Transcendental k (algebraMap R K π) ∧ Ring.KrullDimLE 1 R := by
  have htrans : Transcendental k (algebraMap R K π) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective R K)).mpr
      (transcendental_of_nonzero_nonunit k hπ hunit)
  refine ⟨htrans, ?_⟩
  let A := Algebra.adjoin k {algebraMap R K π}
  let F := IntermediateField.adjoin k {algebraMap R K π}
  let : IsPrincipalIdealRing A := adjoin_transcendental_isPrincipalIdealRing k _ htrans
  let : IsFractionRing A F :=
    IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
      k {algebraMap R K π}
  let : Algebra.IsAlgebraic F K :=
    CharP.FunctionField.isAlgebraic_adjoin_of_trdeg_one k K htr _ htrans
  let U := (integralClosure R K).toSubring
  let : IsFractionRing U K := normalization_isFractionRing R K
  let : IsIntegrallyClosed U :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  have hAU : ∀ a : A, algebraMap A K a ∈ U :=
    fun a => adjoin_jacobson_le_overring k K U
      (integralClosure R K).algebraMap_mem π a.property
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    integrallyClosed_overring_dimensionLEOne_of_arithmetic A F K U hAU
  exact krullDimLE_one_of_integralClosure R K (IsFractionRing.injective R K)

end HereditaryAtomicity.DVRBase
