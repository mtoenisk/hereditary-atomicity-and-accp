import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart
import HereditaryAtomicity.PrimeCounterexample.MixedFrobeniusPolynomialDescent

/-! # The discriminant open of a tagged family over its rational field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart MixedTaggedSheetTransport

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)

private theorem openParameter_descends :
    ∃ u : Coeff K, MvPolynomial.map (algebraMap K E) u = openParameter D.e D.w D.h D.slot D.m D.n :=
  MixedFixedParameterOpen.exists_polynomial_over_constants _ <|
    coefficientEquiv_parameter D.e D.w D.h D.slot D.m D.n
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingEquiv (nextLabel r) D.e_next D.w_next D.h_next

/-- A defining polynomial for the rational parameter open. -/
def rationalOpenPolynomial : Coeff K := Classical.choose D.openParameter_descends

theorem map_rationalOpenPolynomial : MvPolynomial.map (algebraMap K E) D.rationalOpenPolynomial =
    openParameter D.e D.w D.h D.slot D.m D.n := Classical.choose_spec D.openParameter_descends

theorem rationalOpenPolynomial_ne_zero [Nontrivial D.ParameterRing] : D.rationalOpenPolynomial ≠ 0 := by
  intro h
  have hg := D.map_rationalOpenPolynomial
  rw [h, map_zero] at hg
  have hu : IsUnit (algebraMap (Coeff E) D.ParameterRing (openParameter D.e D.w D.h D.slot D.m D.n)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact hu.ne_zero ((congrArg (algebraMap (Coeff E) D.ParameterRing) hg.symm).trans (map_zero _))

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
