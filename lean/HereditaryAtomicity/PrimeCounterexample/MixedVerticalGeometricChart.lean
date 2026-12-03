import HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricOpen
import HereditaryAtomicity.PrimeCounterexample.MixedLocalizedChartDomain

/-! # Integrality of the vertical frame chart from its geometric root action -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart

open Polynomial
open scoped Polynomial

/-- A full joint action over the one-variable function field suffices for integrality on
the entire degree-three and separable vertical locus. -/
theorem chart_isDomain_of_geometric_action {k L I J : Type*} [Field k] [Field L] [Algebra k L]
    [Fintype I] [Fintype J] [Infinite k] [IsAlgClosed k] (b : Fin 3 → L)
    (e w : I → k) (h : I → J → k) (slot : J → ℕ) {m n : ℕ}
    (K : Type*) [Field K] [Algebra L[X] K] [IsFractionRing L[X] K]
    (hb : AlgebraicIndependent k b) (htags : Function.Injective h) (hslot : Function.Injective slot)
    (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n)
    (hfull : Function.Surjective (MixedJointSymmetric.jointAction fun i =>
      (family b e w h slot m n i).map (algebraMap L[X] K))) :
    IsDomain (Chart b e w h slot m n) :=
  MixedLabelledRootAlgebra.chart_isDomain_away_of_joint_action _ _
    (openParameter_ne_zero b e w h slot m n hb htags hslot hm hn hs) K
    (family_monic b e w h slot m n hn fun j => (hs j).2)
    (localized_separable b e w h slot m n hb hn fun j => (hs j).2) hfull

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart
