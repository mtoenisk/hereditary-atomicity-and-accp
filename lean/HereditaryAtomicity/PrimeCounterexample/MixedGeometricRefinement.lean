import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedRefinedProjection
import HereditaryAtomicity.PrimeCounterexample.MixedCommonBalancedBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedGeometricData

/-! # The fixed-seed geometric witness after a balanced repair -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedPrincipalSize CharTwoCounterexample BalancedCover
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
  (F : FixedSeed p S s) (u : Fin s → S) {Z : State p S i} (P : Refinement Z)
local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω
local notation "G" => MixedCommonImage.Stage Ω Z.A
local notation "G'" => MixedCommonImage.Stage Ω P.ring

@[instance_reducible] def Refinement.stageAlgebra : Algebra G G' :=
  (Subalgebra.inclusion (Algebra.adjoin_mono (R := Ω) P.inc)).toRingHom.toAlgebra

/-- The balanced model retains the moving endpoint and the fixed geometric
seed. Every old function keeps its normalized size, and any new element of
size at most one comes from the old geometric ring. -/
def BalancedModel (v : F.Witness Z u) (w : Z.A) (L : ℕ) : Prop :=
  letI := F.algebra Z
  letI := F.faithful Z
  letI : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  letI := v.normal
  letI := v.finite
  letI := v.separable
  letI := Refinement.stageAlgebra P
  let f := MixedCommonImage.oldMap Ω Z.A w
  MixedBalanced.NormalStep (ι := Fin (s+1)) (k := Ω) G f p L ∧
    Nonempty (FactorCover.Ring f (p*L-smallExponent p L) (smallExponent p L) ≃ₐ[G] G')

omit [Algebra (ZMod p) U] in
theorem balancedWitness (v : F.Witness Z u) (w : Z.A) (L : ℕ) (h : BalancedModel F u P v w L) :
    Nonempty (F.Witness P.enlarge u) := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.flat
  let := v.free
  let := v.separable
  let : Algebra S₀ G' := F.algebra P.enlarge
  let : FaithfulSMul S₀ G' := F.faithful P.enlarge
  let : Algebra (FractionRing S₀) (FractionRing G') := FixedSeed.fractionAlgebra S₀ G'
  let : IsScalarTower Ω S₀ G' := F.tower P.enlarge
  let := Refinement.stageAlgebra P
  let : FaithfulSMul G G' := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun z : G' => (z : U)) he))
  have tSeed := IsScalarTower.of_algebraMap_eq (R := S₀) (S := G) (A := G') fun _ => rfl
  have tCoeff := IsScalarTower.of_algebraMap_eq (R := Ω) (S := G) (A := G') fun _ => rfl
  obtain ⟨step,⟨η⟩⟩ := h
  let f := MixedCommonImage.oldMap Ω Z.A w
  obtain ⟨hn,hfree,hfinite,hfix,hsep,_,⟨q,hq,hkeep⟩,_,_⟩ :=
    MixedCommonBoundary.balanced_in_model v.boundary.choose v.boundary.choose_spec.1 f step η
  obtain ⟨_,_,_,_,het,_⟩ := step
  let := hn
  let := hfree
  let := hfinite
  let := hfix
  let := hsep
  let := het
  let : Algebra.Etale G G' := Algebra.Etale.of_equiv η
  let sep : Algebra.IsSeparable (FractionRing S₀) (FractionRing G') := .trans _ (FractionRing G) _
  have sm := MixedBalanced.smooth_height_one_of_etale (C := G') v.smooth
  have hf := Module.Flat.trans S₀ G G'
  have hfree' := Module.Free.trans (R := S₀) (S := G) (M := G')
  let := F.algebra P.enlarge
  let := F.faithful P.enlarge
  let := F.tower P.enlarge
  exact ⟨⟨⟨rfl,hn,hfix,hf,hfree',sep,sm,P.finite_over_endpoint u v.projection⟩,
    q,hq,hkeep (geometricEndpoint Z) v.boundary.choose_spec.2⟩⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
