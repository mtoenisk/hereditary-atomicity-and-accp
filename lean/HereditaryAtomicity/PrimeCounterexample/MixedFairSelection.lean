import HereditaryAtomicity.PrimeCounterexample.MixedFairPolynomialSeed
import HereditaryAtomicity.PrimeCounterexample.MixedScheduledSelection

/-! # Fair normalized mixed tower from the polynomial seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

open MixedGeometricSeed
variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

/-- The selected ordinary and balanced stages in the one common fraction-field
closure. The prime and the number of extra transverse coordinates determine the seed. -/
def selectedFairTower := fairNormalizedTower p s (policy_count _)

theorem selectedFairTower_spec :
    let V := selectedFairTower p s
    V.state 0 = start p s ∧ ∀ i, V.job i = none → V.post i = Refinement.identity _ :=
  fairNormalizedTower_spec p s (policy_count _)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev selectedFairTower (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selectedFairTower p (s+1) hp

abbrev selectedFairTower_spec (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selectedFairTower_spec p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
