import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRound
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenCutoffs
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSelectedDivisors
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAbsoluteBalances

/-! # Fixed-dividend descent on the selected alternating half-stages -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower MixedDivisorDegree MixedDivisorMarking MixedPrincipalSize
open scoped MixedPrimeAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] {S : Subring U} [Algebra.FiniteType ℤ S]
    (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (V : History u (geometricEligible F u))
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)
local notation "sz" => size (ι := Fin (s+1)) (k := Ω)
local notation "G" => V.absoluteHalves F
local notation "L" => V.absoluteLength F
variable [let := F.ambientSeed; ∀ i, IsIntegrallyClosed (V.absoluteHalves F i)]
    [let := F.ambientSeed; ∀ i, Module.Finite (Seed (Fin (s+1)) (ConstantClosure p)) (V.absoluteHalves F i)]
    [let := F.ambientSeed; ∀ i, FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p)) (V.absoluteHalves F i)]

/-- Every numerical, prime and signed-basis estimate for a fixed dividend
comes from the completed half stages of this very history. The first seed
divisor in the common list already suffices for the general divisor bound. -/
theorem absolute_tails
    (W : ∀ i, StepGeometry F u a ha (twoMarks F u) V i)
    (hseed : ∀ c, (L).degree (V.run.ep 0 c) = 8) :
    let := F.ambientSeed
    MixedUnionSize.DivisorTails G (fun j => j%2=1) (V.absoluteRatio F) := by
  let := F.ambientSeed
  let enum := prependSeed (seedForm (p := p) (s := s) false) (seedEnumeration _ (ZMod p))
  let (j : ℕ) : IsNoetherianRing (G j) := Algebra.FiniteType.isNoetherianRing R (G j)
  let (j : ℕ) : Algebra T (G j) := ((algebraMap R (G j)).comp (algebraMap T R)).toAlgebra
  let (j : ℕ) : IsScalarTower T R (G j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let (j : ℕ) : FaithfulSMul T (G j) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((FaithfulSMul.algebraMap_injective R (G j)).comp (MvPolynomial.map_injective _ (algebraMap (ZMod p) Ω).injective))
  let (j : ℕ) : Algebra.IsIntegral T (G j) := integral_stage_over_original (l := Ω)
  have ratio i := V.length_balance F i (W i).prepared (W i).ordinary (W i).balances
  let m i := (V.choice i).data.weights.m
  let M i := m i + (V.choice i).data.weights.n
  have nz b : (V.run.atStage 0).endpoint b ≠ 0 := fun e => (V.stage 0).nonzero_at b (congrArg (fun z : (V.stage 0).A => (z : U)) e)
  have budget := V.run.pole_budget L nz m M (fun i => Nat.zero_lt_of_lt (V.choice i).data.weights.m_large)
    (fun i => (V.choice i).data.weights.loss) hseed ratio
  have ordinary (i : ℕ) : MixedAdaptiveTower.Run.OrdinaryDivisorRound
      (F.fixedCarrier (V.beforeOrdinary i)) (F.fixedCarrier (V.choice i).chosen.next) (V.run.y i : U)
      enum i (m i) (V.choice i).data.weights.n ((L).degree (V.run.ep i (colour i))) := by
    let Y := V.choice i
    let Z := V.beforeOrdinary i
    let v := (W i).prepared
    let := F.algebra Z
    let := F.faithful Z
    let := v.normal
    let := v.finite
    have he := V.length_at F Z v (2*i+1) (V.absoluteHalf_odd F i).symm Z.endpoint (V.run.ep i (colour i))
      (Y.before.keep _).symm
    rw [he,← V.chosen_y i]
    apply F.round_of_ordinary_factors Z u v (seedForm false) Y.chosen (W i).ordinary
      (two_factors F u a ha V i (W i) false)
    exact V.chosen_endpoint_floor F i (W i).ordinary
      ((by norm_num : (1:ℝ) ≤ 7).trans ((budget (i+1)).1 (colour i)).1.le)
  have odd (j : ℕ) (hj : j%2=1) : MixedAdaptiveTower.Run.OrdinaryDivisorRound
      (G j) (G (j+1)) (V.absoluteRatio F j : U) enum (j/2) (m (j/2))
      (V.choice (j/2)).data.weights.n ((L).degree (V.run.ep (j/2) (colour (j/2)))) := by
    have e : j=2*(j/2)+1 := by omega
    have h : (V.absoluteRatio F j : U) = (V.run.y (j/2) : U) := by
      conv_lhs => rw [e]
      exact V.absoluteRatio_odd F _
    rw [h,show G j = F.fixedCarrier (V.beforeOrdinary (j/2)) from (congrArg G e).trans (V.absoluteHalf_odd F _),
      show G (j+1) = F.fixedCarrier (V.choice (j/2)).chosen.next from
        (congrArg G (show j+1=2*(j/2+1) by omega)).trans ((V.absoluteHalf_even F _).trans (V.chosen_carrier F _))]
    exact ordinary _
  have even (j : ℕ) (hj : j%2≠1) : MixedAdaptiveTower.Run.RefinementDivisorRound (G j) (G (j+1)) := by
    have e : j=2*(j/2) := by omega
    rw [show G j = F.fixedCarrier (V.stage (j/2)).toBase from (congrArg G e).trans (V.absoluteHalf_even F _),
      show G (j+1) = F.fixedCarrier (V.beforeOrdinary (j/2)) from
        (congrArg (fun n => G (n+1)) e).trans (V.absoluteHalf_odd F _)]
    exact refinement_divisors F u _ (V.choice _) (W _).old (W _).refinement
  let inc j := (G).monotone (Nat.le_succ j)
  exact V.half_divisor_tails G L hseed ratio enum (prependSeed_surjective _ (seedEnumeration_surjective _ _))
    (V.absoluteRatio F) (fun j hj => (odd j hj (inc j)).1)
    (fun j hj => ⟨(even j hj (inc j)).1,(even j hj (inc j)).2.1⟩)
    (fun j hj => (even j hj (inc j)).2.2) (fun j hj => (odd j hj (inc j)).2)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History
