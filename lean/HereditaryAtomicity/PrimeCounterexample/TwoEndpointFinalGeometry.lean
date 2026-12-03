import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAbsoluteTails
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointClosureBlocks
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenExample
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeedGeometry

/-! # Normal strongly atomic mixed domains failing weak ACCP -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

open MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed MixedPrincipalSize
open MixedPoints MixedRoundPreparation MixedDivisorDegree CharTwoCounterexample Factorization
open scoped MixedPrimeAlgebra Classical
attribute [local instance] FractionRing.liftAlgebra

variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (s+1)
local notation "U" => MixedGeometricSeed.Ambient J Ω
local notation "R" => Seed J Ω
local notation "T" => Seed J (ZMod p)
local notation "S" => ring p s
local notation "Z₀" => initialState p s
local notation "F" => MixedAdaptiveTower.PolynomialSeed.PositiveDimension.geometrySeed p s
local notation "u" => retained p s
local notation "tag" => generators p s
local notation "gen" => generate p s
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
private local instance : Algebra R U := (F).ambientSeed
local notation "φ" => MvPolynomial.map (algebraMap (ZMod p) Ω)

attribute [local instance] ZMod.algebra

set_option maxHeartbeats 900000 in
/-- For each prime and each every positive dimension, the finite-field
selection estimate yields one normal hereditary-atomic domain with maximal
common divisors of every finite tuple, strongly atomic and failing weak ACCP. -/
theorem exists_normal_strongly_atomic_not_weakACCP_of_count
    (count : ∀ i (B : MixedAdaptiveTower.State p S i) (v : (F).Witness B u) (P : Prepared B u),
      P.request = FixedSeed.witnessRequest F u v (twoMarks F u i B v) P.T →
      P.J = baseLabels tag gen B P.request →
        MixedConstantChoice.UniformEntin P.P B.k P.weights.m P.weights.n) :
    ∃ V : History u (geometricEligible F u), V.stage 0 = Z₀ ∧ let D := V.run.domain
      (ringKrullDim D = (s+1 : ℕ) ∧ Algebra.trdeg (ZMod p) (FractionRing D) = (s+1 : ℕ)) ∧
      IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
      (∀ E : Finset D, E.Nonempty → (∀ x ∈ E, x ≠ 0) → ∃ d : D, IsMaximalCommonDivisor E d) ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  obtain ⟨V,h₀,list,bound,old,tensor,normal,sep,steps⟩ := exists_marked_history p s (twoMarks F u) count
  let W i := (steps i).some
  let geo := V.absoluteHalves F
  have facts := V.absoluteFacts F old (fun i => ⟨(W i).prepared⟩)
  let (i : ℕ) : IsIntegrallyClosed (V.stage i).A := normal i
  let (i : ℕ) : IsIntegrallyClosed (geo i) := (facts i).normal
  let (i : ℕ) : Module.Finite R (geo i) := (facts i).finite
  let (i : ℕ) : FaithfulSMul R (geo i) := (facts i).faithful
  let (i : ℕ) : Algebra (FractionRing R) (FractionRing (geo i)) := FractionRing.liftAlgebra R _
  let (i : ℕ) : Algebra.IsSeparable (FractionRing R) (FractionRing (geo i)) := (facts i).separable
  let (i : ℕ) : Algebra Ω (geo i) := ((algebraMap R (geo i)).comp (algebraMap Ω R)).toAlgebra
  let (i : ℕ) : IsScalarTower Ω R (geo i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra Ω (StageUnion.ring geo) := ((algebraMap R (StageUnion.ring geo)).comp (algebraMap Ω R)).toAlgebra
  let : IsScalarTower Ω R (StageUnion.ring geo) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : SMul Ω U := (inferInstance : Algebra Ω U).toSMul
  let : IsScalarTower Ω (StageUnion.ring geo) U := by
    constructor
    intro c x y
    change ((F).embedding (algebraMap Ω R c) * (x : U)) * y =
      algebraMap Ω U c * ((x : U) * y)
    rw [(F).embedding.commutes, mul_assoc]
  let hG := V.absolute_contains F
  let unique i := (facts i).unique
  have initial := seed_degree V h₀
  have hr i := V.length_balance F i (W i).prepared (W i).ordinary (W i).balances
  have tails := History.absolute_tails F u tag gen V W initial
  obtain ⟨v,hv⟩ := V.closureLength_poles geo hG unique
  exact ⟨V,h₀,factorization_of_local_geometry V h₀ list bound (V.closureLength geo hG)
    (fun _ Z => scheduledSize F u Z) (fun _ _ => Iff.rfl)
    (fun i => V.length_scheduled F i (W i).old) (seed_radical_at_stage V h₀ W tensor) initial hr
    (V.closureLength_zero geo hG unique) v hv sep
    (fun x hx _ => V.small_blocks_from_closure geo hG unique tensor (V.absoluteRatio F) (V.absoluteRatio_odd F) tails x hx)⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

/- Preserve the original dimension-s+2 interface. -/
abbrev exists_normal_strongly_atomic_not_weakACCP_of_count (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.exists_normal_strongly_atomic_not_weakACCP_of_count p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
