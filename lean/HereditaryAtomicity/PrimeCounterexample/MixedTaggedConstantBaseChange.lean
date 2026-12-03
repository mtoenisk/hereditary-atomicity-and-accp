import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricFinite
import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricSymmetry
import HereditaryAtomicity.PrimeCounterexample.MixedParameterOpenBaseChange

/-! # Constant-field extension of the tagged simultaneous frame chart -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

open Polynomial MixedParameterOpenBaseChange
open scoped TensorProduct

variable {E I J : Type*} [Field E] [Fintype I] [Fintype J]
  (Ω : Type*) [Field Ω] [Algebra E Ω] (e w : I → E) (h : I → J → E)
  (slot : J → ℕ) (m n : ℕ)

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

/-- Extending the constant field in the actual tagged frame algebra gives the
frame algebra of the coefficientwise-extended family on its discriminant open. -/
def chartConstantBaseChange [Algebra E (Base e w h slot m n)] [Algebra E (Chart e w h slot m n)]
    [IsScalarTower E (Coeff E) (Base e w h slot m n)]
    [IsScalarTower E (Base e w h slot m n) (Chart e w h slot m n)] :
    Ω ⊗[E] Chart e w h slot m n ≃ₐ[Ω]
      Chart (algebraMap E Ω ∘ e) (algebraMap E Ω ∘ w)
        (fun i j => algebraMap E Ω (h i j)) slot m n := by
  let φ := algebraMap E Ω
  let e' := φ ∘ e
  let w' := φ ∘ w
  let h' i := φ ∘ h i
  let g := openParameter e w h slot m n
  let g' := openParameter e' w' h' slot m n
  let hg := map_openParameter_hom φ e w h slot m n
  let U := MixedParameterOpenBaseChange.baseEquiv g g' hg
  apply MixedLabelledRootAlgebra.chartConstantBaseChangeOfEquiv U
    (localized e w h slot m n) (localized e' w' h' slot m n)
  intro i
  let f := MixedLabelledRootAlgebra.coefficientHom U
  have hc : f.toRingHom.comp (algebraMap (Coeff E) (Localization.Away g)) =
      (algebraMap (Coeff Ω) (Localization.Away g')).comp (MvPolynomial.map φ) :=
    RingHom.ext fun p => baseEquiv_tmul_one g g' hg p
  change ((family e w h slot m n i).map (algebraMap _ (Localization.Away g))).map f.toRingHom =
    (family e' w' h' slot m n i).map (algebraMap _ (Localization.Away g'))
  rw [Polynomial.map_map, hc, ← Polynomial.map_map]
  exact congrArg (Polynomial.map (algebraMap _ (Localization.Away g')))
    (map_universalTagged_hom φ (e i) (w i) (h i) slot m n)

/-- Every polynomial in the four cubic parameters is transported coefficientwise
by the constant-field comparison. -/
theorem chartConstantBaseChange_parameter [Algebra E (Base e w h slot m n)]
    [Algebra E (Chart e w h slot m n)] [IsScalarTower E (Coeff E) (Base e w h slot m n)]
    [IsScalarTower E (Base e w h slot m n) (Chart e w h slot m n)] (p : Coeff E) :
    let φ := algebraMap E Ω
    let R := Base e w h slot m n
    let B := Base (φ ∘ e) (φ ∘ w) (fun i j => φ (h i j)) slot m n
    let C := Chart (φ ∘ e) (φ ∘ w) (fun i j => φ (h i j)) slot m n
    chartConstantBaseChange Ω e w h slot m n
      (1 ⊗ₜ[E] algebraMap R (Chart e w h slot m n) (algebraMap (Coeff E) R p)) =
      algebraMap B C (algebraMap (Coeff Ω) B (MvPolynomial.map φ p)) := by
  let φ := algebraMap E Ω
  let g := openParameter e w h slot m n
  let g' := openParameter (φ ∘ e) (φ ∘ w) (fun i => φ ∘ h i) slot m n
  let hg := map_openParameter_hom φ e w h slot m n
  let Q := localized (φ ∘ e) (φ ∘ w) (fun i => φ ∘ h i) slot m n
  unfold chartConstantBaseChange
  refine (MixedLabelledRootAlgebra.chartConstantBaseChangeOfEquiv_parameter
    (MixedParameterOpenBaseChange.baseEquiv g g' hg) (localized e w h slot m n) Q _ (algebraMap _ (Localization.Away g) p)).trans ?_
  exact congrArg (algebraMap (Localization.Away g') (MixedLabelledRootAlgebra.Chart Q))
    (baseEquiv_tmul_one g g' hg p)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart
