import HereditaryAtomicity.PrimeCounterexample.MixedRunConstants
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticUnionNormal
import HereditaryAtomicity.PrimeCounterexample.MixedFairPolicyData
import HereditaryAtomicity.PrimeCounterexample.MixedFairSelection

/-! # Geometric normality of the selected polynomial-seed witness -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

open MixedGeometricSeed MixedPoints
open scoped TensorProduct
variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
local notation "V" => selectedFairTower p s
set_option quotPrecheck false in
local notation "K" => FinalConstants p (V).C

/-- The selected arithmetic domain in dimension `s+1` remains a normal
domain over every algebraic extension of its final coefficient field. -/
theorem selected_fair_geometric_normal (L : Type*) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] :
    IsDomain (L ⊗[K] (V).unionRing) ∧ IsIntegrallyClosed (L ⊗[K] (V).unionRing) :=
  (V).toRun.geometric_normality_of_stages (fun n => ((V).witness n).tensor)
    (fun n => by
      let := (geometrySeed p s).algebra ((V).state n)
      let := (geometrySeed p s).faithful ((V).state n)
      let := (geometrySeed p s).tower ((V).state n)
      exact ((V).witness n).normal) L

/-- The arithmetic union of this selected trajectory is integrally closed. -/
theorem selected_fair_normal : IsIntegrallyClosed (V).unionRing :=
  (V).toRun.arithmetic_normal ((V).toCertifiedRun.normal_of_regularPolicy
    (geometrySeed p s) (retained p s) (generators p s) (generate p s) (divisorMarks p s))

/-- The algebraic constants of the fraction field are precisely those
selected at the finite arithmetic stages. -/
theorem selected_fair_full_constants :
    FunctionField.IsFullConstantField K (FractionRing (V).unionRing) :=
  (selectedFairTower p s).toRun.full_constants (selected_fair_normal p s)
    (selected_fair_geometric_normal p s (AlgebraicClosure (FinalConstants p (selectedFairTower p s).C))).1

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev selected_fair_geometric_normal (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_geometric_normal p (s+1) hp

abbrev selected_fair_normal (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_normal p (s+1) hp

abbrev selected_fair_full_constants (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.selected_fair_full_constants p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
