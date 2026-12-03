import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricFinite
import HereditaryAtomicity.PrimeCounterexample.MixedLocalizedChartDomain

/-! # The geometrically integral simultaneous tagged frame chart -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]
variable (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

/-- Full monodromy over the common coefficient fraction field makes the geometric
labelled chart over the entire discriminant open integral. -/
theorem chart_isDomain [Infinite k] [IsAlgClosed k] (htags : Function.Injective h)
    (hslot : Function.Injective slot) (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) : IsDomain (Chart e w h slot m n) :=
  MixedLabelledRootAlgebra.chart_isDomain_away_of_joint_action (family e w h slot m n) _
    (openParameter_ne_zero e w h slot m n htags hslot hm hn hs) (FractionRing (Coeff k))
    (family_monic e w h slot m n hn fun j => (hs j).2)
    (localized_separable e w h slot m n hn fun j => (hs j).2)
    (MixedUniversalMonodromy.surjective_genericTagged e w h htags slot hslot hm hn hs)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart
