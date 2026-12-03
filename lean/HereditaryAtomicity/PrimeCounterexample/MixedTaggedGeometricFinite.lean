import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricOpen
import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootFaithful

/-! # The finite étale simultaneous tagged frame chart -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]
variable (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

/-- The actual simultaneous labelled coordinate algebra on the cubic discriminant open. -/
abbrev Chart := MixedLabelledRootAlgebra.Chart (localized e w h slot m n)

/-- Over the discriminant open the frame algebra is finite, étale and faithfully flat. -/
theorem chart_finite_etale_faithfullyFlat (hn : 6 < n) (hs : ∀ j, slot j < n) :
    let S := Base e w h slot m n
    let C := Chart e w h slot m n
    Module.Finite S C ∧ Algebra.Etale S C ∧ Module.FaithfullyFlat S C := by
  let P := localized e w h slot m n
  have hmon := localized_monic e w h slot m n hn hs
  have hsep := localized_separable e w h slot m n hn hs
  exact ⟨MixedLabelledRootAlgebra.chart_finite P hmon hsep,
    MixedLabelledRootAlgebra.chart_etale P hmon hsep,
    MixedLabelledRootAlgebra.chart_faithfullyFlat P hmon hsep⟩

/-- The parameters embed into the frame algebra. -/
theorem chart_algebraMap_injective (hn : 6 < n) (hs : ∀ j, slot j < n) :
    Function.Injective (algebraMap (Base e w h slot m n) (Chart e w h slot m n)) :=
  MixedLabelledRootAlgebra.chart_algebraMap_injective _ (localized_monic e w h slot m n hn hs)
    (localized_separable e w h slot m n hn hs)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart
