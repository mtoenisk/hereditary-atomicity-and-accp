import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenSeed
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPointChains

/-! # Strict chains at both initial coordinates of each polynomial history -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

open MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed MixedGeometricSeed Factorization
open scoped MixedPrimeAlgebra
attribute [local instance] ZMod.algebra

variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

theorem points_and_shift_of_polynomial_start
    {eligible : (i : ℕ) → State p (ring p s) i → U → Prop}
    (V : History (retained p s) eligible) (h₀ : V.stage 0 = initialState p s) :
    (∀ b, (V.run.atStage 0).endpoint b ≠ 0 ∧
      ∃ P : (V.run.atStage 0).ring →+* Ω, P ((V.run.atStage 0).endpoint b) = 0) ∧
    (V.run.atStage 0).endpoint true = (V.run.atStage 0).endpoint false - 1 := by
  have points (b : Bool) : (V.run.atStage 0).endpoint b ≠ 0 ∧
      ∃ P : (V.run.atStage 0).ring →+* Ω, P ((V.run.atStage 0).endpoint b) = 0 := by
    change (V.stage 0).marked.endpoint b ≠ 0 ∧ ∃ P : (V.stage 0).A →+* Ω, P ((V.stage 0).marked.endpoint b) = 0
    rw [h₀]
    exact initial_points p s b
  have translated : (V.run.atStage 0).endpoint true = (V.run.atStage 0).endpoint false - 1 := by
    change (V.stage 0).marked.endpoint true = (V.stage 0).marked.endpoint false - 1
    rw [h₀]
    exact initial_difference p s
  exact ⟨points,translated⟩

/-- The two named seed coordinates in the polynomial history generate the unit ideal.
Both generate infinite strict chains in precisely its arithmetic union. -/
theorem endpoint_obstruction
    {eligible : (i : ℕ) → State p (ring p s) i → U → Prop}
    (V : History (retained p s) eligible) (h₀ : V.stage 0 = initialState p s) :
    let z := V.run.ep 0 false
    let w := V.run.ep 0 true
    w = z-1 ∧ IsCoprime z w ∧ HasStrictPrincipalIdealChainAt z ∧ HasStrictPrincipalIdealChainAt w ∧
      ¬ IsWeakACCP V.run.domain := by
  obtain ⟨points,translated⟩ := points_and_shift_of_polynomial_start p s V h₀
  have shift : V.run.ep 0 true = V.run.ep 0 false - 1 := by
    change V.run.inc 0 _ = V.run.inc 0 _ - 1
    rw [translated,map_sub,map_one]
  have chains := V.run.strict_chains_of_seed_points (fun b => (points b).1) (fun b => (points b).2)
  refine ⟨shift,?_,chains false,chains true,V.run.not_weakACCP_of_seed_points
    (fun b => (points b).1) (fun b => (points b).2) translated⟩
  rw [shift]
  exact ⟨1,-1,by ring⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
