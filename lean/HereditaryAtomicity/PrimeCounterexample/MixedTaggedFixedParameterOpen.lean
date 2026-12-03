import HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistFiniteEtale
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedRationalOpen
import Mathlib.RingTheory.RingHom.Etale

/-! # The fixed parameter algebra is a principal open of cubic space over the rational field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedAffineDescent MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)

variable [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]

private theorem parameterAction_X (σ : E ≃ₐ[K] E) (i : Fin 4) :
    D.parameterAction.act σ (algebraMap (Coeff E) D.ParameterRing (MvPolynomial.X i)) =
      algebraMap (Coeff E) D.ParameterRing (MvPolynomial.X i) := by
  let Fr := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ
  change Fr ^ j.val = σ at hj
  rw [← hj, map_pow]
  change (deckRepresentation K E D.parameterFrobenius D.parameterFrobenius_period Fr ^ j.val) _ = _
  rw [deckRepresentation_frobenius, AlgEquiv.coe_pow]
  apply Function.IsFixedPt.iterate
  exact baseEquiv_X D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next i

variable [@IsScalarTower K E D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra E D.ParameterRing).toSMul kparam.toSMul]

/-- The descended parameter algebra is the coordinate algebra of a principal open over K. -/
def fixedParameterOpenEquiv : Localization.Away D.rationalOpenPolynomial ≃ₐ[K] fixed D.parameterAction :=
  MixedFixedParameterOpen.equivFixed _ _ D.map_rationalOpenPolynomial D.parameterAction D.parameterAction_X

theorem fixedParameterOpenEquiv_X (i : Fin 4) :
    (D.fixedParameterOpenEquiv
      (algebraMap (Coeff K) (Localization.Away D.rationalOpenPolynomial) (MvPolynomial.X i)) :
        D.ParameterRing) = algebraMap (Coeff E) D.ParameterRing (MvPolynomial.X i) :=
  MixedFixedParameterOpen.equivFixed_X _ _ D.map_rationalOpenPolynomial D.parameterAction
    D.parameterAction_X i

variable [Nontrivial D.ParameterRing] (v : ∀ i, Coset (d i) (r i))
    [kchart : Algebra K D.SheetRing]
    [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    (period : nextNumber r d v ^ Module.finrank K E = 1)
    [echart : Algebra E D.SheetRing]
    [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]

/-- Restrict the parameter map to the descended chart. -/
def rationalStructureMap : Localization.Away D.rationalOpenPolynomial →ₐ[K] D.Twist v period :=
  (fixedStructureMap D.parameterAction (D.action v period) (D.structural_equivariance v period)).comp
    D.fixedParameterOpenEquiv.toAlgHom

/-- The four parameters as elements of the arithmetic twist. -/
def rationalCoefficientMap : Coeff K →ₐ[K] D.Twist v period :=
  (D.rationalStructureMap v period).comp
    (IsScalarTower.toAlgHom K (Coeff K) (Localization.Away D.rationalOpenPolynomial))

@[simp]
theorem rationalCoefficientMap_X (i : Fin 4) :
    (D.rationalCoefficientMap v period (MvPolynomial.X i) : D.SheetRing) =
      algebraMap D.ParameterRing D.SheetRing (algebraMap (Coeff E) D.ParameterRing (MvPolynomial.X i)) :=
  congrArg (algebraMap D.ParameterRing D.SheetRing) (D.fixedParameterOpenEquiv_X i)

/-- The structural algebra over the principal open in the four rational parameters. -/
abbrev rationalAlgebra : Algebra (Localization.Away D.rationalOpenPolynomial) (D.Twist v period) :=
  (D.rationalStructureMap v period).toRingHom.toAlgebra

theorem rationalAlgebra_tower :
    letI := D.rationalAlgebra v period
    @IsScalarTower K (Localization.Away D.rationalOpenPolynomial) (D.Twist v period)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
  let := D.rationalAlgebra v period
  exact IsScalarTower.of_algebraMap_eq fun k => ((D.rationalStructureMap v period).commutes k).symm

private theorem etale_comp_equiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S) (f : S →+* T) (hf : f.Etale) : (f.comp e.toRingHom).Etale := by
  let := e.toRingHom.toAlgebra
  let := f.toAlgebra
  let := (f.comp e.toRingHom).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R S := RingHom.Etale.of_bijective (f := e.toRingHom) e.bijective
  have : Algebra.Etale S T := hf
  exact Algebra.Etale.comp R S T

variable [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

/-- The arithmetic twist is finite étale over the rational discriminant open. -/
theorem twist_finite_etale_over_rational_open :
    letI := D.rationalAlgebra v period
    Module.Finite (Localization.Away D.rationalOpenPolynomial) (D.Twist v period) ∧
      Algebra.Etale (Localization.Away D.rationalOpenPolynomial) (D.Twist v period) := by
  let e := D.fixedParameterOpenEquiv.toRingEquiv
  let f := (fixedStructureMap D.parameterAction (D.action v period) (D.structural_equivariance v period)).toRingHom
  obtain ⟨hf, he⟩ := D.twist_finite_etale v period
  have hf' : f.Finite := hf
  have he' : f.Etale := he
  exact ⟨hf'.comp e.finite, etale_comp_equiv e f he'⟩

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
