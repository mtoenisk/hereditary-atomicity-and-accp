import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedBalanced
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedGeometricRound

/-! # A single balanced repair for the geometric and marked conditions -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced

open CharTwoCounterexample BalancedCover MixedPrincipalSize MixedDivisorDegree TwoEndpointTower
open scoped TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {ι k Ω U : Type} [Field k] [Field Ω] [Field U] [Algebra Ω U] [IsAlgClosed U] [IsAlgClosed Ω]
    [Finite ι] [Nonempty ι] [Algebra k Ω] [Algebra k U] [IsScalarTower k Ω U]
    [Algebra.IsSeparable k Ω] [Algebra.IsIntegral k Ω]
variable (T : Stage U) [Algebra k T.ring] [IsScalarTower k T.ring U]
local notation "Geo" => MixedCommonImage.Stage Ω T.ring
local notation "fG" => MixedCommonImage.oldMap Ω T.ring

variable [IsIntegrallyClosed (MixedCommonImage.Stage Ω T.ring)]
    [Algebra (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
    [Module.Finite (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
    [FaithfulSMul (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]

variable [StageFractionSeparable (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
variable
    [hgeom : IsDomain (Ω ⊗[k] T.ring)]

include k hgeom in
/-- The scheduled arithmetic children, generic separability, geometric integrality,
all radical ideals and the marked minimum are realized at the same auxiliary prime.
The large-prime choice precedes the finite component and applies to its actual
geometric presentation along the equivalence supplied by GeometricRound. -/
theorem eventually_marked_geometric_round (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP Ω p]
    [PerfectRing Ω p] (Q : BoundaryFibre (ι := ι) (k := Ω) Geo) (hq : ∀ t, t=Q)
    (f : T.ring) (hf : ∀ a : FractionRing T.ring, a^p ≠ algebraMap T.ring _ f)
    (hbig : 3 ≤ size (ι := ι) (k := Ω) Geo (fG f)) :
    ∃ N : ℕ, ∀ L ≥ N, L.Prime → GeometricRound (ι := ι) (k := k) (Ω := Ω) T p L f ∧
      let n := smallExponent p L
      let D := FactorCover.Ring (fG f) (p*L-n) n
      ∃ (_ : IsDomain D) (_ : IsIntegrallyClosed D) (_ : Module.Finite (Seed ι Ω) D)
        (_ : FaithfulSMul (Seed ι Ω) D),
        (∀ J : Ideal Geo, J.IsRadical → (J.map (algebraMap Geo D)).IsRadical) ∧
        ∀ (J : Ideal Geo) (μ : ℝ), (∀ a ∈ J, a ≠ 0 → μ ≤ size (ι := ι) (k := Ω) Geo a) →
          ∀ z ∈ J.map (algebraMap Geo D), z ≠ 0 → μ ≤ size (ι := ι) (k := Ω) D z := by
  let := MixedCommonImage.oldAlgebra Ω T.ring
  let := MixedCommonImage.oldTower Ω k T.ring
  let := MixedCommonImage.literalPushout Ω k T.ring
  let K := FractionRing T.ring
  have : CharP T.ring p := charP_of_injective_algebraMap (algebraMap k T.ring).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have acts (a : T.ring) : algebraMap K U (algebraMap T.ring K a) = a.val :=
    (IsScalarTower.algebraMap_apply T.ring K U a).symm
  have hprim (a : Geo) : a^p ≠ fG f := fun h =>
    nonpower_geometric_adjoin (k := k) (Ω := Ω) p (T.ring : Set U)
      (fun y hy => ⟨_,acts ⟨y,hy⟩⟩) (algebraMap T.ring K f) hf a
      ((congrArg Subtype.val h).trans (acts f).symm)
  obtain ⟨M,hM⟩ := eventually_geometric_round (ι := ι) (k := k) (Ω := Ω) T p Q hq f hf hbig
  obtain ⟨N,hN⟩ := eventually_marked_normalStep Geo p Q hq (fG f)
    (fraction_nonpower p hp.out.pos (fG f) hprim) hbig
  exact ⟨max M N,fun L hL hprime => ⟨hM L (by omega) hprime,(hN L (by omega) hprime).2⟩⟩

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced
