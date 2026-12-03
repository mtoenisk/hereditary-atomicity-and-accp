import HereditaryAtomicity.PrimeCounterexample.MixedFairAbsolute
import HereditaryAtomicity.PrimeCounterexample.MixedFairPolicyData
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticFractionSteps
import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteCarriers
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization
import HereditaryAtomicity.PrimeCounterexample.MixedFairEligibility

/-! # Hereditary factorization for the designated arithmetic and geometric policy -/
noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedDivisorDegree MixedPrincipalSize MixedEndpoints MixedPoints CharTwoCounterexample
open scoped MixedPrimeAlgebra
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
  (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ] (a : ρ → S)
  (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
  (marks : ∀ i (Z : State p S i), F.WitnessWithConstants u Z → Finset (Z.A →+* ConstantClosure p))
  (T : FairRun (F.regularPolicy u a ha marks) (fun _ Z => F.eligible Z)
          (fun _ _ refinement => RefinedChildren refinement))
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
variable [Algebra (Seed (Fin (s+1)) (ConstantClosure p)) U] [IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p)) U] (hF : algebraMap (Seed (Fin (s+1)) (ConstantClosure p)) U = F.embedding.toRingHom)
local notation "hs" => F.absoluteSeed_mem hF T.toRun
local notation "G" => T.absoluteHalves hs
local notation "facts" => F.absoluteHalfFacts hF T.toCertifiedRun (fun _ _ v => FixedSeed.WitnessWithConstants.toGeometry v)
variable [∀ i, IsIntegrallyClosed (T.toRun.absoluteHalves (F.absoluteSeed_mem hF T.toRun) i)]
    [∀ i, Module.Finite (Seed (Fin (s+1)) (ConstantClosure p))
      (T.toRun.absoluteHalves (F.absoluteSeed_mem hF T.toRun) i)]
    [∀ i, FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p))
      (T.toRun.absoluteHalves (F.absoluteSeed_mem hF T.toRun) i)]

omit [IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p)) U] in
/-- The selected ratio has its prescribed weighted size in the union.
Both sizes are computed in the geometric rings of this very run. -/
theorem FairRun.regular_length_balance (i : ℕ) :
    let L := T.absoluteLength G (T.union_le_absoluteHalves hs)
    (((T.round i).prep.weights.m+(T.round i).prep.weights.n : ℕ) : ℝ) * L.degree (T.y i) =
      (T.round i).prep.weights.m * L.degree (T.e i) := by
  dsimp only
  let := F.algebra (T.state i)
  let := F.faithful (T.state i)
  let := F.tower (T.state i)
  let := (T.witness i).normal
  let := (T.witness i).finite
  let := F.algebra (T.round i).chosen.next
  let := F.faithful (T.round i).chosen.next
  let := F.tower (T.round i).chosen.next
  let := (T.ordinaryWitness i).normal
  let := (T.ordinaryWitness i).finite
  let β := F.absoluteEvenEquiv hF T.toCertifiedRun i
  let γ := F.absoluteOddEquiv hF T.toCertifiedRun i
  let x := geometricEndpoint (T.state i)
  let y : MixedCommonImage.Stage Ω (T.round i).chosen.next.A :=
    MixedCommonImage.oldMap Ω (T.round i).chosen.A (T.round i).chosen.y
  let m : ℝ := (T.round i).prep.weights.m
  let mn : ℝ := ((T.round i).prep.weights.m + (T.round i).prep.weights.n : ℕ)
  let hG := T.union_le_absoluteHalves hs
  have ratio := T.toRun.absoluteLength_stage G hG (2*i+1) (T.y i) (γ y) rfl
  have endpoint := T.toRun.absoluteLength_stage G hG (2*i) (T.e i) (β x) rfl
  rw [ratio,endpoint]
  exact (congrArg (fun a : ℝ => mn*a) (MixedOrdinaryExcess.size_equiv γ y)).trans
    ((F.ordinary_size_balance u a ha T.toCertifiedRun i).1.trans
      (congrArg (fun b : ℝ => m*b) (MixedOrdinaryExcess.size_equiv β x)).symm)

/-- On the actual regular policy, every non-ACCP subring has the full
transcendence degree and the same prime spectrum.  The domain is hereditary
atomic and weak ACCP, with its strictly increasing endpoint-ideal chain. -/
theorem FairRun.conclusion_of_regular_absolute
    (source : MvPolynomial (Fin (s+1)) (ZMod p) ≃+* S)
    (seed : ∃ j : Fin (s+1), (T.e 0 : U) = F.embedding (MvPolynomial.X j))
    (radical : ∀ i, IsRadical (T.state i).endpoint)
    (post : ∀ i, SeparableInclusion (T.post i).inc)
    (tails : MixedUnionSize.DivisorTails G (fun j => j%2 = 0) (T.absoluteHalfCoordinate hs)) :
    Conclusion p (s+1) T.unionRing T.e := by
  let (i : ℕ) : Algebra (FractionRing R) (FractionRing (G i)) := FixedSeed.fractionAlgebra R (G i)
  let (i : ℕ) : Algebra.IsSeparable (FractionRing R) (FractionRing (G i)) := (facts i).separable
  let (i : ℕ) : Algebra Ω (G i) := ((algebraMap R (G i)).comp (algebraMap Ω R)).toAlgebra
  let (i : ℕ) : IsScalarTower Ω R (G i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra Ω (StageUnion.ring G) := ((algebraMap R (StageUnion.ring G)).comp (algebraMap Ω R)).toAlgebra
  let : IsScalarTower Ω R (StageUnion.ring G) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hG := T.union_le_absoluteHalves hs
  have hold (i : ℕ) : T.ring i ≤ (G (2*i)).toSubring := by
    change _ ≤ (T.absoluteHalf hs (2*i)).toSubring
    rw [T.toRun.absoluteHalf_even]
    exact fun _ hx => Algebra.subset_adjoin hx
  have hy (i : ℕ) : (T.y i : U) ∈ G (2*i+1) := by
    change _ ∈ T.absoluteHalf hs (2*i+1)
    rw [T.toRun.absoluteHalf_odd]
    exact (T.absoluteOrdinaryCoordinate hs i).property
  apply T.conclusion_of_absolute G hG source
    (T.toCertifiedRun.initialProjection_of_regularPolicy F u a ha marks)
    (T.toCertifiedRun.boundedTags_of_regularPolicy F u a ha marks)
    (T.toCertifiedRun.normal_of_regularPolicy F u a ha marks) radical
    (T.toCertifiedRun.ordinaryFibres_of_regularPolicy F u a ha marks) hold hy _ _ _
    (T.toRun.fractionStep_separable_of_halves
      (T.toCertifiedRun.separable_of_regularPolicy F u a ha marks) post) (fun i => (facts i).unique)
    (fun i => (T.witness i).tensor) (T.absoluteHalfCoordinate hs) (fun _ _ => rfl) tails
  · exact seed.imp fun j h => h.trans (RingHom.congr_fun hF (MvPolynomial.X j)).symm
  · intro i
    have h := T.regular_length_balance F u a ha marks hF i
    dsimp only at h
    rw [T.toRun.absoluteLength_stage G hG (2*i+1) (T.y i) ⟨(T.y i : U),hy i⟩ rfl,
      T.toRun.absoluteLength_stage G hG (2*i) (T.e i) ⟨(T.e i : U),hold i (T.state i).endpoint.property⟩ rfl] at h
    exact h
  · intro i z hz hp
    let := F.algebra (T.state i)
    let := F.faithful (T.state i)
    let := F.tower (T.state i)
    let := (T.witness i).normal
    let := (T.witness i).finite
    refine F.qualifies T.toRun (T.absoluteLength G hG) i (T.witness i).normal (T.witness i).finite ?_ z hz hp
    dsimp only
    intro w
    let β := F.absoluteEvenEquiv hF T.toCertifiedRun i
    let x := MixedCommonImage.oldMap Ω (T.ring i) w
    exact (T.toRun.absoluteLength_stage G hG (2*i) (T.intoUnion i w) (β x) rfl).trans
      (MixedOrdinaryExcess.size_equiv β x)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
