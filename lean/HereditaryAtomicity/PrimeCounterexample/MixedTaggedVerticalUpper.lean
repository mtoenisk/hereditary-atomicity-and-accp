import HereditaryAtomicity.PrimeCounterexample.MixedTaggedFixedParameterOpen
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeCoefficientChart
import HereditaryAtomicity.PrimeCounterexample.MixedFamilyPointEstimate

/-! # Uniform upper bounds on a fixed arithmetic tagged twist -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedAffineDescent MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity

attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)

variable [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
  [@IsScalarTower K E D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra E D.ParameterRing).toSMul kparam.toSMul]

variable [Nontrivial D.ParameterRing]
    [kchart : Algebra K D.SheetRing]
    [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    [echart : Algebra E D.SheetRing]
    [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
    [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

open scoped TensorProduct Polynomial RatFunc
/-- The three nonconstant cubic coefficients as functions on the actual twist. -/
def twistSlopeMap (v : ∀ i, Coset (d i) (r i))
    (period : nextNumber r d v ^ Module.finrank K E = 1) :
    MixedSlopeCoefficientChart.Slopes K →ₐ[K] D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v period :=
  (D.rationalCoefficientMap (kparam := kparam) (kchart := kchart) (echart := echart) v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)

/-- One upper bound works for all finite constant extensions of a fixed
twist. The geometric condition is imposed once at the generic slope. -/
theorem exists_twist_point_upper (v : ∀ i, Coset (d i) (r i))
    (period : nextNumber r d v ^ Module.finrank K E = 1)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (F Ω : Type*) [Field F] [Algebra (MixedSlopeCoefficientChart.Slopes K) F] [IsFractionRing (MixedSlopeCoefficientChart.Slopes K) F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra (MixedSlopeCoefficientChart.Slopes K) Ω] [IsScalarTower (MixedSlopeCoefficientChart.Slopes K) F Ω]
    (hgeo : letI := (D.twistSlopeMap (kparam := kparam) (kchart := kchart) (echart := echart) v period).toRingHom.toAlgebra
      IsDomain (Ω ⊗[MixedSlopeCoefficientChart.Slopes K] D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v period)) :
    ∃ g C : ℕ, ∀ (L : Type*) [Field L] [Fintype L] [Algebra K L] (e s : ℕ),
      Fintype.card L = p^e*s → p^e ≤ s → g^2+3*g+1 < p^e →
        Nat.card (D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v period →ₐ[K] L) ≤ (Fintype.card L)^4+C*(Fintype.card L)^3*s := by
  let U := MixedSlopeCoefficientChart.Slopes K
  let a := D.rationalOpenPolynomial
  let T := Localization.Away a
  let B := D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v period
  let := D.rationalAlgebra (kparam := kparam) (kchart := kchart) (echart := echart) v period
  let := MixedSlopeCoefficientChart.lineAlgebra K a
  let := MixedSlopeCoefficientChart.slopeAlgebra K a
  let := (D.twistSlopeMap (kparam := kparam) (kchart := kchart) (echart := echart) v period).toRingHom.toAlgebra
  let : Algebra U[X] B := ((algebraMap T B).comp (algebraMap U[X] T)).toAlgebra
  have : IsScalarTower K U B := IsScalarTower.of_algebraMap_eq fun _ =>
    ((D.twistSlopeMap (kparam := kparam) (kchart := kchart) (echart := echart) v period).commutes _).symm
  have : IsScalarTower U U[X] T := MixedSlopeCoefficientChart.slope_line_tower K a
  have : IsScalarTower U T B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower U[X] T B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := MixedSlopeCoefficientChart.lineLocalization K a
  obtain ⟨hfin,het⟩ := D.twist_finite_etale_over_rational_open (kparam := kparam) (kchart := kchart) (echart := echart) v period
  let : Module.Finite T B := hfin
  let : Algebra.Etale T B := het
  let : IsDomain (Ω ⊗[U] B) := hgeo
  exact MixedFamilyPointEstimate.exists_uniform_point_bound K T B (MvPolynomial.finSuccEquiv K 3 a) p F Ω

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
