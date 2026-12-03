import HereditaryAtomicity.PrimeCounterexample.MixedServedModel
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedGeometricRound

/-! # Balanced service in the fixed arithmetic and geometric overfield -/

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

omit [Algebra (ZMod p) U] in
/-- In a completed geometric stage, every qualifying arithmetic request
has a literal balanced refinement with the same active endpoint. -/
theorem repairEligible (v : F.WitnessWithConstants u Z) (z : U) (qualified : F.eligible Z z) :
    ∃ P : Refinement Z, Served F u v z P ∧ Nonempty (F.WitnessWithConstants u P.enlarge) := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing (Seed (Fin (s+1)) Ωₚ)) (FractionRing G) :=
    FixedSeed.fractionAlgebra (Seed (Fin (s+1)) Ωₚ) G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.separable
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  let : Finite Z.k := Z.finiteK
  have : Algebra.IsIntegral Z.k Ωₚ := Algebra.IsIntegral.tower_top (ZMod p)
  have : IsDomain (Ωₚ ⊗[Z.k] Z.A) := v.tensor
  obtain ⟨w,hw,hsize,hprim⟩ := (F.eligible_iff Z v.normal v.finite z).mp qualified
  let A := stageMarks Z
  obtain ⟨base,hbase⟩ := MixedBalanced.eventually_geometric_round (ι := Fin (s+1)) (k := Z.k) (Ω := Ωₚ)
    A p v.boundary.choose v.boundary.choose_spec.1 w hprim (by linarith)
  obtain ⟨L,hL,hprime⟩ := Nat.exists_infinite_primes base
  obtain ⟨step,g,_hinj,_hbase,prep,hfin,children,sep,td,hmodel⟩ := hbase L hL hprime
  let C := FactorCover.Ring w (p*L-smallExponent p L) (smallExponent p L)
  let h := algebraMap Z.A C
  let B := Stage.image g (fun b => h (A.endpoint b)) (h A.ratio)
  let P : Refinement Z := ⟨B.ring,prep.le,hfin⟩
  obtain ⟨e,_hx,_hy⟩ := hmodel
  have model : BalancedModel F u P v.toGeometry w L := ⟨step,⟨e⟩⟩
  have tensor : P.enlarge.geometricallyIntegral :=
    @td P.enlarge.coefficientAlgebra P.enlarge.coefficientTower
  exact ⟨P,⟨hw ▸ children,⟨w,hw,L,hprime,model⟩,sep⟩,
    ⟨⟨(balancedWitness F u P v.toGeometry w L model).some,tensor⟩⟩⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
