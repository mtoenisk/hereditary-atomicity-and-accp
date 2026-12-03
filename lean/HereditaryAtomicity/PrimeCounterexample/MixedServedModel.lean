import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRefinement
import HereditaryAtomicity.PrimeCounterexample.MixedRegularPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedFairEligibility
import HereditaryAtomicity.PrimeCounterexample.MixedFairSplits

/-! # Local certificates retained at a served balanced request -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedPrincipalSize CharTwoCounterexample BalancedCover
open TwoEndpointTower MixedBalanced
open scoped MixedPrimeAlgebra TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [IsAlgClosed U]
  [Algebra (ConstantClosure p) U] [CharP U p] [Algebra (ZMod p) U]
  {S : Subring U} [Algebra.FiniteType ℤ S] (F : FixedSeed p S s) (u : Fin s → S)
  {Z : State p S i}
local notation "Ωₚ" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ωₚ Z.A

abbrev stageMarks (Z : State p S i) : Stage U := ⟨Z.A,fun _ => Z.endpoint,1⟩

/-- A served request retains the chosen arithmetic children, the actual
finite factor-cover presentation, and generic separability of its inclusion. -/
def Served (v : F.WitnessWithConstants u Z) (z : U) (P : Refinement Z) : Prop :=
  Children Ωₚ p (stageMarks Z) (stageMarks P.enlarge) P.inc z ∧
    (∃ w : Z.A, (w : U)=z ∧ ∃ L : ℕ, L.Prime ∧ BalancedModel F u P v.toGeometry w L) ∧
    letI := (Subring.inclusion P.inc).toAlgebra
    letI : FaithfulSMul Z.A P.ring := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (Subring.inclusion_injective _)
    Algebra.IsSeparable (FractionRing Z.A) (FractionRing P.ring)

variable {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

/-- A successful request is attached to the actual intervening arithmetic
ring. Its presentation and adjacent separability remain accessible after
passing to the infinite witness. -/
def servedModel {i : ℕ} {Z : State p S i} (Y : Round u a ha Z) (z : U)
    (P : Refinement Y.chosen.next) : Prop :=
  RefinedChildren Y z P ∧ ∃ v : F.WitnessWithConstants u Y.chosen.next, Served F u v z P

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
