import HereditaryAtomicity.PrimeCounterexample.MixedCertifiedDivisorPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedRefinementDivisors
import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteDivisorTails
import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteCarriers
import HereditaryAtomicity.PrimeCounterexample.MixedServedModel

/-! # Divisor cutoffs for the prescribed fair tower and its geometric norm -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedDivisorMarking MixedCommonImage MixedPrincipalSize
open scoped MixedPrimeAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
    (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "T₀" => Seed (Fin (s+1)) (ZMod p)
local notation "sz" => size (ι := Fin (s+1)) (k := Ω)
variable (z : (Seed (Fin (s+1)) (ZMod p)))
variable (C : FairRun (F.regularPolicy u a ha (F.divisorMarks u z)) (fun _ Z => F.eligible Z) (fun _ _ r => servedModel F u a ha r))
local notation "V" => C.toRun
/-- The original endpoint remains reduced after every ordinary stage
and every balanced repair chosen by this run. -/
theorem fair_seed_radical (idle : ∀ j, C.job j = none → C.post j = Refinement.identity _)
    (hz : z ≠ 0) (initial : IsRadical (F.primePolynomialMap (C.toRun.state 0) z)) (i : ℕ) :
    IsRadical (F.primePolynomialMap (C.toRun.state i) z) ∧ IsRadical (F.primePolynomialMap (C.toRun.round i).chosen.next z) := by
  apply F.certified_seed_radical u a ha z C.toCertifiedRun hz initial _ i
  intro j hj
  rw [C.toRun.next_eq j]
  cases eq : C.job j with
  | none =>
    rw [idle j eq, Refinement.enlarge_id]
    exact hj
  | some b =>
    obtain ⟨v,_,⟨w,_,L,_,model⟩,_⟩ := (C.repaired j b eq).2
    exact F.balanced_seed_radical u (C.post j) v.toGeometry model z hj

variable [ambient : Algebra (Seed (Fin (s+1)) (ConstantClosure p)) U] (hF : algebraMap (Seed (Fin (s+1)) (ConstantClosure p)) U = F.embedding.toRingHom)
local notation "hs" => F.absoluteSeed_mem hF V
local notation "G" => C.toRun.absoluteHalves hs
local notation "hG" => C.toRun.union_le_absoluteHalves hs
variable [∀ i, IsIntegrallyClosed (C.toRun.absoluteHalves (F.absoluteSeed_mem hF C.toRun) i)]
    [∀ i, Module.Finite (Seed (Fin (s+1)) (ConstantClosure p)) (C.toRun.absoluteHalves (F.absoluteSeed_mem hF C.toRun) i)]
    [∀ i, FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p)) (C.toRun.absoluteHalves (F.absoluteSeed_mem hF C.toRun) i)]
local notation "L" => C.toRun.absoluteLength G hG

/-- Every fixed dividend has a single exponent bound and cutoff for all
later ordinary steps, including every intervening actual fair refinement. -/
theorem fair_divisor_tails (idle : ∀ i, C.job i = none → C.post i = Refinement.identity _)
    (hseed : (L).degree (C.toRun.e 0) = 8)
    (hsize : ∀ i, (((C.toRun.round i).prep.weights.m + (C.toRun.round i).prep.weights.n : ℕ) : ℝ)*(L).degree (C.toRun.y i) =
      (C.toRun.round i).prep.weights.m*(L).degree (C.toRun.e i)) :
    MixedUnionSize.DivisorTails G (fun j => j%2=0) (C.toRun.absoluteHalfCoordinate hs) := by
  have ha' : ambient = F.ambientSeed := Algebra.algebra_ext _ _ (RingHom.congr_fun hF)
  subst ambient
  let := F.ambientSeed
  have compat : algebraMap R U = F.embedding.toRingHom := rfl
  let seedMem := F.absoluteSeed_mem compat C.toRun
  let halves := C.toRun.absoluteHalves seedMem
  let arithmeticInside := C.toRun.union_le_absoluteHalves seedMem
  let runLength := C.toRun.absoluteLength halves arithmeticInside
  let (i : ℕ) : IsNoetherianRing (halves i) := Algebra.FiniteType.isNoetherianRing R (halves i)
  let (i : ℕ) : Algebra T₀ (halves i) := ((algebraMap R (halves i)).comp (algebraMap T₀ R)).toAlgebra
  let (i : ℕ) : IsScalarTower T₀ R (halves i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let (i : ℕ) : FaithfulSMul T₀ (halves i) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((FaithfulSMul.algebraMap_injective R (halves i)).comp (MvPolynomial.map_injective _ (algebraMap (ZMod p) Ω).injective))
  let (i : ℕ) : Algebra.IsIntegral T₀ (halves i) :=
    integral_stage_over_original (k := ZMod p) (l := Ω) (ι := Fin (s+1)) (B := halves i)
  apply C.toRun.absolute_divisor_tails seedMem runLength hseed hsize (prependSeed z (seedEnumeration _ (ZMod p)))
    (prependSeed_surjective z (seedEnumeration_surjective _ _))
  · intro i
    let Z := C.toRun.state i
    let Y := (C.toRun.round i).chosen
    let v := (C.witness i).toGeometry
    let v' := (C.ordinaryWitness i).toGeometry
    let := F.algebra Z
    let := F.faithful Z
    let := v.normal
    let := v.finite
    let := F.algebra Y.next
    let := F.faithful Y.next
    let nextNormal := v'.normal
    let nextFinite := v'.finite
    let : Algebra R (Stage Ω Y.A) := F.algebra Y.next
    let : FaithfulSMul R (Stage Ω Y.A) := F.faithful Y.next
    let : IsIntegrallyClosed (Stage Ω Y.A) := nextNormal
    let : Module.Finite R (Stage Ω Y.A) := nextFinite
    let β := F.absoluteEvenEquiv compat C.toCertifiedRun i
    let γ := F.absoluteOddEquiv compat C.toCertifiedRun i
    have he : runLength.degree (C.toRun.e i) = sz (Stage Ω Z.A) (geometricEndpoint Z) :=
      (C.toRun.absoluteLength_stage halves arithmeticInside (2*i) (C.toRun.e i)
        (β (geometricEndpoint Z)) rfl).trans (MixedOrdinaryExcess.size_equiv β (geometricEndpoint Z))
    let x := oldMap Ω Y.A Y.x
    have hx : runLength.degree (C.toRun.e (i+1)) = sz (Stage Ω Y.A) x := by
      have val : (C.toRun.e (i+1) : U) = (γ x : U) := by
        change (((C.toRun.state (i+1)).endpoint : (C.toRun.state (i+1)).A) : U) = (Y.x : U)
        rw [C.toRun.next_eq i]
        rfl
      exact (C.toRun.absoluteLength_stage halves arithmeticInside (2*i+1) (C.toRun.e (i+1))
        (γ x) val).trans (MixedOrdinaryExcess.size_equiv γ x)
    rw [he]
    apply F.round_of_ordinary_factors Z u v z Y v' (F.certified_ordinary_factors u a ha z C.toCertifiedRun i)
    have lower := (C.toRun.endpoint_budget runLength hseed hsize (i+1)).1.1
    rw [← hx]
    linarith [show (0:ℝ) ≤ 1/(2:ℝ)^(i+1) by positivity]
  · intro i
    change Run.RefinementDivisorRound (F.fixedCarrier (C.toRun.round i).chosen.next) (F.fixedCarrier (C.toRun.state (i+1)))
    rw [C.toRun.next_eq i]
    cases hj : C.job i with
    | none =>
      rw [idle i hj]
      exact F.refinement_of_identity (C.toRun.round i).chosen.next
    | some b =>
      obtain ⟨v,_,⟨w,_,j,_,hd⟩,_⟩ := (C.repaired i b hj).2
      exact F.refinement_of_balanced_model u (C.post i) v.toGeometry hd

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
