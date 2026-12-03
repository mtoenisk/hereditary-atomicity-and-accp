import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSelectedDivisors
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAbsoluteBalances
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticRadical
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointInitialGeometry

/-! # The translated seed hyperplanes in the alternating tower -/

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

private theorem initial_form (b : Bool) :
    ((Z₀).marked.endpoint b : U) = (F).embedding (φ (seedForm b)) := by
  rw [initial_endpoint]
  change MixedGeometricSeed.seedMap J (algebraMap (ZMod p) Ω) (seedForm b) =
    MixedGeometricSeed.seedMap J (RingHom.id Ω) (φ (seedForm b))
  exact (MixedGeometricSeed.seedMap_change J (algebraMap (ZMod p) Ω) (RingHom.id Ω) _).symm

private theorem initial_radical (b : Bool) : IsRadical ((F).primePolynomialMap (Z₀).toBase (seedForm b)) := by
  let f := φ (seedForm (p := p) (s := s) b)
  have eq : f = MvPolynomial.X 0 - MvPolynomial.C (if b then (1 : Ω) else 0) := by
    cases b <;> simp [f,seedForm]
  let E := fullEquiv p s
  let I := (Ideal.span {f} : Ideal R)
  let : I.IsPrime := by
    change (Ideal.span {f}).IsPrime
    rw [eq]
    exact MixedGeometricSeed.fibre_prime s (if b then (1 : Ω) else 0)
  have hf : f ≠ 0 := fun e => seedForm_nonzero b
    ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap (ZMod p) Ω).injective)).mp e)
  have pf : Prime f := (Ideal.span_singleton_prime hf).mp (inferInstance : I.IsPrime)
  have image : (F).primePolynomialMap (Z₀).toBase (seedForm b) = E f := by
    apply Subtype.ext
    exact (fullEquiv_value p s f).symm
  rw [image]
  exact ((MulEquiv.prime_iff E).mpr pf).isRadical

variable {p s}
variable (V : History (retained p s) (geometricEligible (MixedAdaptiveTower.PolynomialSeed.PositiveDimension.geometrySeed p s) (retained p s)))
    (h₀ : V.stage 0 = initialState p s)
local notation "G" => V.absoluteHalves F
local notation "L" => V.closureLength G (V.absolute_contains F)

include h₀ in
private theorem seed_value (b : Bool) : (V.run.ep 0 b : U) = (F).embedding (φ (seedForm b)) := by
  change ((V.stage 0).marked.endpoint b : U) = _
  rw [h₀]
  exact initial_form p s b

include h₀ in
set_option maxHeartbeats 900000 in
/-- Radicality of the two original seed coordinates descends to each arithmetic stage. -/
theorem seed_radical_at_stage
    (W : ∀ i, StepGeometry F u tag gen (twoMarks F u) V i)
    (tensor : ∀ i, (V.stage i).toBase.geometricallyIntegral) (i : ℕ) (b : Bool) :
    IsRadical (Subring.inclusion (V.run.mono (Nat.zero_le i)) ((V.run.atStage 0).endpoint b)) := by
  have h := seed_radicals F u tag gen V W b (by rw [h₀]; exact initial_radical p s b) i
  apply (V.stage i).toBase.radical_of_geometric (tensor i)
  have he : MixedCommonImage.oldMap Ω (V.stage i).A
      (Subring.inclusion (V.run.mono (Nat.zero_le i)) ((V.run.atStage 0).endpoint b)) =
        (F).primePolynomialMap (V.stage i).toBase (seedForm b) := Subtype.ext (seed_value V h₀ b)
  exact he.symm ▸ h

include h₀ in
set_option maxHeartbeats 800000 in
/-- Each of the two original seed hyperplanes has normalized degree eight. -/
theorem seed_degree [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite R (G i)]
    [∀ i, FaithfulSMul R (G i)] (b : Bool) : (L).degree (V.run.ep 0 b) = 8 := by
  let f := φ (seedForm (p := p) (s := s) b)
  change (MixedUnionSize.length G).degree (V.toClosure G (V.absolute_contains F) (V.run.ep 0 b)) = _
  rw [show V.toClosure G (V.absolute_contains F) (V.run.ep 0 b) =
      StageUnion.inclusion G 0 (algebraMap R (G 0) f) from Subtype.ext (seed_value V h₀ b),
    MixedUnionSize.length_inclusion,size_seed_polynomial (G 0) f (fun h =>
      seedForm_nonzero b ((map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap (ZMod p) Ω).injective)).mp h))]
  have hf : f.totalDegree = 1 := by
    have eq : f = MvPolynomial.X 0 - MvPolynomial.C (if b then (1 : Ω) else 0) := by
      cases b <;> simp [f,seedForm]
    rw [eq,sub_eq_add_neg,← map_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X _
    · cases b <;> simp
  norm_num [hf]

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

/- Preserve the original dimension-s+2 interface. -/
abbrev seed_radical_at_stage (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.seed_radical_at_stage p (s+1) hp

abbrev seed_degree (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.seed_degree p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
