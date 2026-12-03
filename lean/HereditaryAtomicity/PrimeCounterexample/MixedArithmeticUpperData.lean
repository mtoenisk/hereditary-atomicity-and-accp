import HereditaryAtomicity.PrimeCounterexample.MixedTaggedVerticalUpper

/-! # Uniform constants for the whole family of fixed affine twists -/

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

open scoped TensorProduct

/-- The geometric generic fibres for the finitely many fixed covers need
to be checked only once. Their genus and error constants then work over
every finite extension of the original field. -/
theorem exists_uniform_slice_bounds (period : ∀ v, nextNumber r d v ^ Module.finrank K E = 1)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (U Ω : Type*) [Field U] [Algebra (MixedSlopeCoefficientChart.Slopes K) U] [IsFractionRing (MixedSlopeCoefficientChart.Slopes K) U]
    [Field Ω] [IsAlgClosed Ω] [Algebra U Ω] [Algebra (MixedSlopeCoefficientChart.Slopes K) Ω] [IsScalarTower (MixedSlopeCoefficientChart.Slopes K) U Ω]
    (hgeo : ∀ v, letI := (D.twistSlopeMap (kparam := kparam) (kchart := kchart) (echart := echart) v (period v)).toRingHom.toAlgebra
      IsDomain (Ω ⊗[MixedSlopeCoefficientChart.Slopes K] D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v (period v))) :
    ∃ g A : ((i : I) → Coset (d i) (r i)) → ℕ,
      ∀ v (L : Type*) [Field L] [Fintype L] [Algebra K L] (e s : ℕ),
        Fintype.card L = p^e*s → p^e ≤ s → (g v)^2+3*g v+1 < p^e →
          Nat.card (D.Twist (kparam := kparam) (kchart := kchart) (echart := echart) v (period v) →ₐ[K] L) ≤
            (Fintype.card L)^4+A v*(Fintype.card L)^3*s := by
  classical
  choose g A hu using fun v => D.exists_twist_point_upper (kparam := kparam) (kchart := kchart) (echart := echart) v (period v) p U Ω (hgeo v)
  exact ⟨g,A,hu⟩

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
