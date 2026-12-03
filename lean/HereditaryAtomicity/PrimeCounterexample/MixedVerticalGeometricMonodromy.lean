import HereditaryAtomicity.PrimeCounterexample.MixedVerticalCompositum
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalGroupTransfer
import HereditaryAtomicity.PrimeCounterexample.MixedCommonTaggedSwaps

/-! # Full geometric monodromy of the common vertical line -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

open Polynomial MixedJointSymmetric MixedCommonLineCritical MixedCommonLineBaseChange
open scoped Polynomial

attribute [local instance] Polynomial.algebra geometricAlgebra

universe u

variable {k : Type u} [Field k] [Infinite k] [IsAlgClosed k] {I J : Type*} [Fintype I] [Fintype J]

/-- Over the algebraic closure of the three slope constants and a single indeterminate,
the Galois group of the cyclically labelled sections on the same vertical line
realizes all choices of root permutations independently. -/
theorem surjective_geometric_verticalTagged (e w : I → k) (h : I → J → k)
    (htags : Function.Injective h) (slot : J → ℕ) (hslot : Function.Injective slot)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    Function.Surjective (jointAction (fun i => (verticalTagged (e i) (w i) (h i) slot m n).map
      (algebraMap (LineField k) (GeometricField k)))) := by
  classical
  let K := LineField k
  let Ω := Ambient k
  let H := GeometricField k
  let C := ClosedConstants k
  let F (i : I) := verticalTagged (e i) (w i) (h i) slot m n
  let P (i : I) := (F i).map (algebraMap K H)
  let M := JointField P
  let : Normal K H := MixedGeometricConstants.normal_compositum (DirectionField k) K Ω
  let : IsFractionRing C[X] H := geometricFraction k
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed (DirectionField k)
  have hf (i : I) : F i ≠ 0 := by
    change verticalTagged (e i) (w i) (h i) slot m n ≠ 0
    unfold verticalTagged
    rw [← MixedVerticalParameters.universalTagged_map]
    exact (((MixedTangentLineMap.universalTagged_monicOfDegree (m := m) (e i) (w i) (h i) slot
      hn (fun j => (hs j).2)).monic.map _).map _).ne_zero
  apply MixedVerticalGroupTransfer.geometric_surjective_of_swaps (GeometricField k) F hf
    (surjective_verticalTagged e w h htags slot hslot hm hn hs)
  have he (i : I) := verticalTagged_geometric k (e i) (w i) (h i) slot m n
  have prep := tagged_common_line_swaps (F := H) (M := M)
    (slopes (L := C) k) (slopes_independent k) e w h htags slot hslot hm hn hs
  let q (i : I) := (MixedTangentLineMap.universalTagged (e i) (w i) (h i) slot m n).map
    ((algebraMap C[X] H).comp (verticalMap (k := k) (slopes (L := C) k)))
  have hpq : P = q := funext he
  let : IsSplittingField H M (∏ i, q i) := by
    rw [← hpq]
    infer_instance
  intro i
  change ∃ t : M ≃ₐ[H] M, (MulAction.toPermHom _ ((P i).rootSet M) t).IsSwap ∧
    ∀ j ≠ i, MulAction.toPermHom _ ((P j).rootSet M) t = 1
  let swap (R : I → H[X]) := ∃ t : M ≃ₐ[H] M, (MulAction.toPermHom _ ((R i).rootSet M) t).IsSwap ∧
    ∀ j ≠ i, MulAction.toPermHom _ ((R j).rootSet M) t = 1
  exact (congrArg swap hpq).mpr (prep.2 i)

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
