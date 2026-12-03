import HereditaryAtomicity.PrimeCounterexample.TwoEndpointClosureSize

/-! # Transport of bounded divisor blocks through the geometric half-stages -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower CharTwoCounterexample StageUnion MixedPrincipalSize MixedDivisorDegree MixedPoints
open scoped TensorProduct WithZero
attribute [local instance] FractionRing.liftAlgebra closureFractionAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)
variable {ι : Type} [Algebra (Seed ι (ConstantClosure p)) U]
    (G : ℕ →o Subalgebra (Seed ι (ConstantClosure p)) U)
    (old : ∀ i, (V.stage i).A ≤ (G (2*i)).toSubring)

variable [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, FaithfulSMul (Seed ι (ConstantClosure p)) (G i)]

variable [Nonempty ι] [∀ i, Algebra (ConstantClosure p) (G i)] [∀ i, IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, Algebra.IsSeparable (FractionRing (Seed ι (ConstantClosure p))) (FractionRing (G i))]
    [Algebra (ConstantClosure p) (ring G)] [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (ring G)]
    (hboundary : ∀ i, ∃ q : BoundaryFibre (ι := ι) (k := (ConstantClosure p)) (G i), ∀ z, z=q)

private theorem odd_index_injective : Set.InjOn (fun j : ℕ => j/2) {i | i%2=1} := by
  intro i hi j hj h
  change i/2=j/2 at h
  change i%2=1 at hi
  change j%2=1 at hj
  omega

private theorem odd_coordinate {A : Type*} (v w : ℕ → A) (h : ∀ i, w (2*i+1) = v i)
    (j : ℕ) (hj : j%2=1) : v (j/2) = w j :=
  (h (j/2)).symm.trans (congrArg w (show 2*(j/2)+1=j by omega))

omit [Algebra (ConstantClosure p) U] in
include hboundary in
private theorem geometric_ratio_blocks (y : ∀ i, G (i+1)) (t : ℕ → ring G)
    (hy : ∀ i, (y (2*i+1) : U) = (t i : U))
    (tails : MixedUnionSize.DivisorTails G (fun i => i%2=1) y)
    (w : ring G) (hw : w ≠ 0) : HasSmallBlockDivisors (MixedUnionSize.length G) (ConstantClosure p) t w := by
  let (i : ℕ) : IsDomain ((ConstantClosure p) ⊗[(ConstantClosure p)] G i) :=
    (Algebra.TensorProduct.lid (ConstantClosure p) (G i)).injective.isDomain _
  apply MixedUnionSize.small_blocks_of_tails (Ω := ConstantClosure p) G hboundary _ y _ odd_index_injective t _ tails w hw
  exact fun i hi => Subtype.ext (odd_coordinate (fun n => (t n : U)) (fun n => (y n : U)) hy i hi)

variable [IsScalarTower (ConstantClosure p) (ring G) U]

include hboundary in
set_option maxHeartbeats 800000 in
/-- Local balanced gaps and ordinary descent on the geometric half-stages
give arithmetic small blocks with their original finite-constant scalars. -/
theorem small_blocks_from_closure
    (tensor : ∀ i, (V.stage i).toBase.geometricallyIntegral)
    (y : ∀ i, G (i+1)) (hy : ∀ i, (y (2*i+1) : U) = V.run.y i)
    (tails : MixedUnionSize.DivisorTails G (fun i => i%2=1) y)
    (w : V.run.domain) (hw : w ≠ 0) :
    HasSmallBlockDivisors (V.closureLength G old) (FinalConstants p V.C) V.run.y w := by
  let g := V.toClosure G old
  let j := IsScalarTower.toAlgHom (ConstantClosure p) (ring G) U
  have fixes (a : V.run.domain) : j (g a) = (a : U) := Subring.coe_inclusion (V.unionSubring_le G old) a
  refine V.small_blocks_of_geometric tensor g j fixes (V.closureLength G old) (MixedUnionSize.length G)
    (fun _ => rfl) (fun i => g (V.run.y i)) (fun _ => rfl) ?_
  exact geometric_ratio_blocks G hboundary y _ (fun i => (hy i).trans (fixes (V.run.y i)).symm) tails (g w)
    ((map_ne_zero_iff _ (V.toClosure_injective G old)).mpr hw)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History
