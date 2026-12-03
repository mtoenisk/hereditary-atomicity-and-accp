import HereditaryAtomicity.PrimeCounterexample.MixedTaggedFixedParameterOpen
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedConstantBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalRootFibre
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeCoefficientChart

/-! # The slope fibres of the descended tagged twist after splitting its constants -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

/-- A fixed element in the extended form becomes the same element of the split algebra. -/
theorem furtherBaseChangeEquiv_one_tmul {K E A : Type*} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]
    [FiniteDimensional K E] [IsGalois K E] (ρ : Action K E A) (k : Type*) [Field k]
    [Algebra K k] [Algebra E k] [IsScalarTower K E k] (a : fixed ρ) :
    furtherBaseChangeEquiv ρ k (1 ⊗ₜ[K] a) = 1 ⊗ₜ[E] (a : A) := by
  simp only [furtherBaseChangeEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  change (1 : k) ⊗ₜ[E] comparison ρ (1 ⊗ₜ[K] a) = _
  rw [comparison_tmul, one_smul]

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity
open scoped TensorProduct

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)
  [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
  [@IsScalarTower K E D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra E D.ParameterRing).toSMul kparam.toSMul]
  [Nontrivial D.ParameterRing] [kchart : Algebra K D.SheetRing]
  [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
  [echart : Algebra E D.SheetRing]
  [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
  [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]
  (v : ∀ i, Coset (d i) (r i)) (period : nextNumber r d v ^ Module.finrank K E = 1)

attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable (k C : Type*) [Field k] [Algebra K k] [Algebra E k] [IsScalarTower K E k]
  [Field C] [Algebra K C] [Algebra k C] [IsScalarTower K k C]

/-- Over a field containing the splitting constants, the fibre of the arithmetic
form at a slope triple is the entire labelled curve of the corresponding vertical pencil. -/
def verticalFiberEquiv (b : Fin 3 → C)
    [Nontrivial (MixedVerticalGeometricChart.Base b ((algebraMap E k) ∘ D.e) ((algebraMap E k) ∘ D.w)
      (fun s j => algebraMap E k (D.h s j)) D.slot D.m D.n)] :
    letI := ((D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)).toRingHom.toAlgebra
    letI := MixedVerticalParameterPushout.slopeEvaluation (k := K) b
    C ⊗[MvPolynomial (Fin 3) K] D.Twist v period ≃ₐ[C]
      MixedVerticalGeometricChart.Chart b ((algebraMap E k) ∘ D.e) ((algebraMap E k) ∘ D.w)
        (fun s j => algebraMap E k (D.h s j)) D.slot D.m D.n := by
  let φ := algebraMap E k
  let e' := φ ∘ D.e
  let w' := φ ∘ D.w
  let h' s j := φ (D.h s j)
  let R := Base e' w' h' D.slot D.m D.n
  let B := Chart e' w' h' D.slot D.m D.n
  let A := D.Twist v period
  let U := MvPolynomial (Fin 3) K
  let V := MvPolynomial (Fin 3) k
  let q := (D.rationalCoefficientMap v period).comp (MixedSlopeCoefficientChart.slopeEmbedding K)
  let : Algebra U A := q.toRingHom.toAlgebra
  have : IsScalarTower K U A := .of_algebraMap_eq fun x => (q.commutes x).symm
  let : Algebra V B := MixedVerticalGeometricChart.chartSlopeAlgebra e' w' h' D.slot D.m D.n
  have : IsScalarTower k V B := MixedVerticalGeometricChart.chartSlopeTower e' w' h' D.slot D.m D.n
  let : Algebra K B := .compHom B (algebraMap K k)
  have : IsScalarTower K k B := .of_algebraMap_eq fun _ => rfl
  let : Algebra U C := MixedVerticalParameterPushout.slopeEvaluation (k := K) b
  let : Algebra V C := MixedVerticalParameterPushout.slopeEvaluation (k := k) b
  have : IsScalarTower U V C := by
    apply IsScalarTower.of_algebraMap_eq'
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval b (MvPolynomial.C c) = MvPolynomial.aeval b (MvPolynomial.map (algebraMap K k) (MvPolynomial.C c))
      simp [IsScalarTower.algebraMap_apply K k C]
    · intro i
      change MvPolynomial.aeval b (MvPolynomial.X i : U) = MvPolynomial.aeval b (MvPolynomial.map (algebraMap K k) (MvPolynomial.X i))
      simp
  let g : k ⊗[K] A ≃ₐ[k] B := (D.geometricEquiv v period k).trans
    (chartConstantBaseChange k D.e D.w D.h D.slot D.m D.n)
  have hX (j : Fin 3) : MixedVerticalSpread.formMap g (algebraMap U A (MvPolynomial.X j)) =
      algebraMap V B (MvPolynomial.X j) := by
    have hq : q (MvPolynomial.X j) = D.rationalCoefficientMap v period (MvPolynomial.X j.succ) := by
      simp [q, MixedSlopeCoefficientChart.slopeEmbedding]
    change g (1 ⊗ₜ[K] q (MvPolynomial.X j)) = _
    rw [hq, MixedVerticalGeometricChart.chartSlopeAlgebra_X]
    let a := D.rationalCoefficientMap v period (MvPolynomial.X j.succ)
    have hgeo : D.geometricEquiv v period k (1 ⊗ₜ[K] a) = 1 ⊗ₜ[E] (a : D.SheetRing) :=
      MixedAffineDescent.furtherBaseChangeEquiv_one_tmul (D.action v period) k a
    change chartConstantBaseChange k D.e D.w D.h D.slot D.m D.n
      (D.geometricEquiv v period k (1 ⊗ₜ[K] a)) = _
    rw [hgeo, show (a : D.SheetRing) = _ from D.rationalCoefficientMap_X v period j.succ]
    simpa only [MvPolynomial.map_X] using
      chartConstantBaseChange_parameter k D.e D.w D.h D.slot D.m D.n (MvPolynomial.X j.succ)
  exact (MixedVerticalSpread.fiberEquiv (Ω := C) g (MixedVerticalSpread.formMap_comp_of_variables g hX)).trans
    (MixedVerticalGeometricChart.chartFiberEquiv b e' w' h' D.slot D.m D.n D.large D.slots)

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
