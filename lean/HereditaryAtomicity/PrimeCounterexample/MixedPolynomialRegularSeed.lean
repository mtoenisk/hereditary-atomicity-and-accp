import HereditaryAtomicity.PrimeCounterexample.MixedInitialGeometry
import HereditaryAtomicity.PrimeCounterexample.MixedLiteralSeedTensor
import HereditaryAtomicity.PrimeCounterexample.MixedRegularPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRequests
import HereditaryAtomicity.FieldCardinality

/-! # Initial arithmetic geometry and divisor marks for the polynomial seed -/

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
theorem ambientCountable : Countable U := by
  let : Countable Ω := countable_of_algebraic (ZMod p) Ω
  let : Countable P := CharTwoCounterexample.Schedule.countable_of_finiteType Ω P
  let : Countable (FractionRing P) := (IsLocalization.mk'_surjective (S := FractionRing P) P⁰).countable
  exact countable_of_algebraic (FractionRing P) U

def initialRegularWitness : (F).WitnessWithConstants u Z₀ :=
  ⟨initialWitness p s,@tensor_domain p s inferInstance (Z₀).coefficientAlgebra⟩

/-- Every round marks the original endpoint and the growing seed divisor
enumeration before choosing the arithmetic parameters. -/
def divisorMarks (i : ℕ) (Z : State p A₀ i) (v : (F).WitnessWithConstants u Z) :=
  (F).protectingPoints Z u v.toGeometry (MvPolynomial.X 0)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev ambientCountable (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.ambientCountable p (s+1) hp

abbrev initialRegularWitness (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.initialRegularWitness p (s+1) hp

abbrev divisorMarks (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.divisorMarks p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
