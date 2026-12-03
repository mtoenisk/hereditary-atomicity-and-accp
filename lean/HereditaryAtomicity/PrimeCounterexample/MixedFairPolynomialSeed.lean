import HereditaryAtomicity.PrimeCounterexample.MixedRegularRun
import HereditaryAtomicity.PrimeCounterexample.MixedFairTransport
import HereditaryAtomicity.PrimeCounterexample.MixedPolynomialRegularSeed

/-! # The polynomial seed's normalized fair arithmetic run with divisor probes -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

open MixedGeometricSeed MixedDivisorDegree
open scoped nonZeroDivisors MixedPrimeAlgebra
variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (s+1)
local notation "U" => Ambient J Ω
local notation "P" => Seed J Ω
local notation "A₀" => ring p s
local notation "Z₀" => start p s
local notation "a" => generators p s
local notation "ha" => generate p s
local notation "u" => retained p s
local notation "F" => geometrySeed p s

private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
private local instance : Countable U := ambientCountable p s

def fairNormalizedTower (count : Count u a ha (fun _ Z => (F).WitnessWithConstants u Z)
    ((F).regularPolicy u a ha (divisorMarks p s))) :=
  ((F).fairRegularRun u a ha (divisorMarks p s) count Z₀ (initialRegularWitness p s)).choose

theorem fairNormalizedTower_spec (count : Count u a ha (fun _ Z => (F).WitnessWithConstants u Z)
    ((F).regularPolicy u a ha (divisorMarks p s))) :
    let V := fairNormalizedTower p s count
    V.state 0 = Z₀ ∧ ∀ i, V.job i = none → V.post i = Refinement.identity _ :=
  ((F).fairRegularRun u a ha (divisorMarks p s) count Z₀ (initialRegularWitness p s)).choose_spec

/-- The same fair normalized run in the format used by hereditary
factorization. Its geometric models remain available in fairNormalizedTower. -/
def fairChildTower (count : Count u a ha (fun _ Z => (F).WitnessWithConstants u Z)
    ((F).regularPolicy u a ha (divisorMarks p s))) :
    FairRun ((F).regularPolicy u a ha (divisorMarks p s)) (fun _ Z => (F).eligible Z)
      (fun _ _ r => RefinedChildren r) :=
  (fairNormalizedTower p s count).mapRepair (fun _ _ _ _ _ h => h.1)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev fairNormalizedTower (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fairNormalizedTower p (s+1) hp

abbrev fairNormalizedTower_spec (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fairNormalizedTower_spec p (s+1) hp

abbrev fairChildTower (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fairChildTower p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
