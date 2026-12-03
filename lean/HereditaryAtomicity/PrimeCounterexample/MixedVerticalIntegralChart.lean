import HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricMonodromy

/-! # The integral vertical curve over the algebraically closed slope field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart

open Polynomial MixedVerticalParameters MixedCommonLineBaseChange
open scoped Polynomial

attribute [local instance] Polynomial.algebra geometricAlgebra

universe u

/-- Over the algebraic closure of the slope constants the simultaneous root cover on
the punctured vertical line is integral. The generic geometric root action supplies the
input for the total chart. -/
theorem chart_isDomain {k : Type u} [Field k] [Infinite k] [IsAlgClosed k]
    {I J : Type*} [Fintype I] [Fintype J] (e w : I → k) (h : I → J → k)
    (htags : Function.Injective h) (slot : J → ℕ) (hslot : Function.Injective slot) {m n : ℕ}
    (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    IsDomain (Chart (slopes (L := ClosedConstants k) k) e w h slot m n) := by
  classical
  let C := ClosedConstants k
  let H := GeometricField k
  let b := slopes (L := C) k
  have : IsFractionRing C[X] H := geometricFraction k
  apply chart_isDomain_of_geometric_action b e w h slot H (slopes_independent k) htags hslot hm hn hs
  let F (i : I) := (verticalTagged (e i) (w i) (h i) slot m n).map (algebraMap (LineField k) H)
  have hF : F = (fun i => (family b e w h slot m n i).map (algebraMap C[X] H)) := by
    funext i
    rw [family, Polynomial.map_map]
    exact verticalTagged_geometric k (e i) (w i) (h i) slot m n
  let acts (f : I → H[X]) := Function.Surjective (MixedJointSymmetric.jointAction f)
  exact (congrArg acts hF).mp (surjective_geometric_verticalTagged e w h htags slot hslot hm hn hs)

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart
