import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricHistory
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenSeed
import HereditaryAtomicity.PrimeCounterexample.MixedPolynomialRegularSeed

/-! # The same geometric polynomial seed for the alternating construction -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

open MixedGeometricSeed MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed
open scoped MixedPrimeAlgebra nonZeroDivisors

variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
local notation "S₀" => ring p s
local notation "Z" => initialState p s
local notation "F" => MixedAdaptiveTower.PolynomialSeed.PositiveDimension.geometrySeed p s
local notation "u" => retained p s
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
private local instance : Countable U := MixedAdaptiveTower.PolynomialSeed.PositiveDimension.ambientCountable p s

/-- Both projections over the prime field start on the entire polynomial
ring. The active chart is the first one-endpoint chart verbatim. -/
theorem initial_geometric_data :
    Nonempty ((F).Witness (Z).toBase u) ∧ (Z).toBase.geometricallyIntegral ∧
      Projected (p := p) (Z).marked (Z).inc u := by
  refine ⟨⟨(MixedAdaptiveTower.PolynomialSeed.PositiveDimension.initialRegularWitness p s).toGeometry⟩,(MixedAdaptiveTower.PolynomialSeed.PositiveDimension.initialRegularWitness p s).tensor,?_⟩
  intro c
  rw [initial_endpoint]
  let E := equiv p s
  exact integral_coordinates_of_polynomial_seed s E.toRingHom
    (E.toRingHom.isIntegral_of_surjective E.surjective)
    (fun z => ⟨z,RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) S₀)
      (E.toRingHom.comp MvPolynomial.C)) z⟩) (if c then 1 else 0)

/-- Select both endpoints' ordinary and balanced rounds on a single common
seed of any positive dimension. All inputs to the remaining finite
field estimates are produced on the actual prepared old ring. -/
theorem exists_marked_history
    (marks : ∀ i (B : MixedAdaptiveTower.State p S₀ i), (F).Witness B u → Finset (B.A →+* Ω))
    (count : ∀ i (B : MixedAdaptiveTower.State p S₀ i) (v : (F).Witness B u) (T : Prepared B u),
      T.request = FixedSeed.witnessRequest F u v (marks i B v) T.T →
      T.J = baseLabels (generators p s) (generate p s) B T.request →
        MixedConstantChoice.UniformEntin T.P B.k T.weights.m T.weights.n) :
    ∃ V : History u (geometricEligible F u), V.stage 0 = Z ∧
      V.IncludesSeedMarks (generators p s) (generate p s) ∧ (∀ i, V.BoundedTags i) ∧
      (∀ i, Nonempty ((F).Witness (V.stage i).toBase u)) ∧
      (∀ i, (V.stage i).toBase.geometricallyIntegral) ∧
      (∀ i, IsIntegrallyClosed (V.stage i).A) ∧
      (∀ i, SeparableInclusion (V.run.ordinary i).le) ∧
      ∀ i, Nonempty (StepGeometry F u (generators p s) (generate p s) marks V i) := by
  obtain ⟨⟨old⟩,tensor,proj⟩ := initial_geometric_data p s
  exact exists_geometric_history F u (generators p s) (generate p s) Z old tensor proj marks count

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

/- Preserve the original dimension-s+2 interface. -/
abbrev initial_geometric_data (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.initial_geometric_data p (s+1) hp

abbrev exists_marked_history (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.exists_marked_history p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
