import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistDimension
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedConstantBaseChange

/-! # Geometric integrality of the fixed arithmetic twist for the tagged cubics -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

/-- The tagged resultant open over the finite splitting constants is nonempty
by faithful extension to their algebraic closure. -/
theorem openParameter_ne_zero_over_field {E I J : Type*} [Field E] [Fintype I] [Fintype J]
    (e w : I → E) (h : I → J → E) (slot : J → ℕ) (m n : ℕ)
    (htags : Function.Injective h) (hslot : Function.Injective slot)
    (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    openParameter e w h slot m n ≠ 0 := by
  let Ω := AlgebraicClosure E
  let φ := algebraMap E Ω
  have hi : Function.Injective (fun i => φ ∘ h i) := by
    intro i j he
    exact htags (funext fun t => φ.injective (congrFun he t))
  intro he
  have hmap := map_openParameter_hom φ e w h slot m n
  rw [he, map_zero] at hmap
  exact openParameter_ne_zero (φ ∘ e) (φ ∘ w) (fun i => φ ∘ h i) slot m n hi hslot hm hn hs hmap.symm

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open MixedTaggedGeometricChart MixedTaggedSheetTransport MixedFrobeniusDensity
open scoped TensorProduct

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    {r d : I → ℕ} [Fintype I] [Fintype J] (D : Family K E I J r d)
    [Nontrivial D.ParameterRing]
    [kparam : Algebra K D.ParameterRing]
    [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
      (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]
    [kchart : Algebra K D.SheetRing]
    [@IsScalarTower K D.ParameterRing D.SheetRing kparam.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    [eparam : Algebra E D.ParameterRing]
    [@IsScalarTower E (Coeff E) D.ParameterRing Algebra.toSMul
      (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul eparam.toSMul]
    [echart : Algebra E D.SheetRing]
    [@IsScalarTower E D.ParameterRing D.SheetRing eparam.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
    [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]
    (v : ∀ i, Coset (d i) (r i)) (period : nextNumber r d v ^ Module.finrank K E = 1)

/-- For the prescribed tag-separated factors and every lift of the cyclic
residue-label permutation, extending the actual fixed ring to any field
still gives a domain. -/
theorem isDomain_twist_baseChange (htags : Function.Injective D.h)
    (hslot : Function.Injective D.slot) (hm : 0 < D.m) (hs : ∀ j, 6 < D.slot j)
    (F : Type*) [Field F] [Algebra K F] : IsDomain (F ⊗[K] D.Twist v period) := by
  let Ω := AlgebraicClosure E
  let φ := algebraMap E Ω
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K E Ω
  let e' := φ ∘ D.e
  let w' := φ ∘ D.w
  let h' i j := φ (D.h i j)
  have htag' : Function.Injective h' := by
    intro i j he
    exact htags (funext fun t => φ.injective (congrFun he t))
  have : IsDomain (Chart e' w' h' D.slot D.m D.n) :=
    chart_isDomain e' w' h' D.slot D.m D.n htag' hslot hm D.large (fun j => ⟨hs j,D.slots j⟩)
  have : IsDomain (Ω ⊗[E] D.SheetRing) :=
    (chartConstantBaseChange Ω D.e D.w D.h D.slot D.m D.n).injective.isDomain _
  exact MixedAffineDescent.fixed_isDomain_baseChange (D.action v period) Ω F

/-- The entire expected affine-geometric input for the point estimate. -/
theorem twist_geometric_properties (htags : Function.Injective D.h)
    (hslot : Function.Injective D.slot) (hm : 0 < D.m) (hs : ∀ j, 6 < D.slot j)
    (F : Type*) [Field F] [Algebra K F] :
    Algebra.FiniteType K (D.Twist v period) ∧
    ringKrullDim (D.Twist v period) = 4 ∧ IsDomain (F ⊗[K] D.Twist v period) :=
  ⟨D.twist_finiteType v period, D.ringKrullDim_twist v period,
    D.isDomain_twist_baseChange v period htags hslot hm hs F⟩

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family
