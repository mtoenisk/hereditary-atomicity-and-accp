import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPolynomialObstruction

/-! # Coordinates of the two marked endpoints in the common overfield -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

open MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed MixedGeometricSeed Factorization
open scoped MixedPrimeAlgebra
variable (p d : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (d+1)) Ω
private local instance : Algebra Ω U := (constantsMap p d).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

variable {eligible : (i : ℕ) → State p (ring p d) i → Ambient (Fin (d+1)) (ConstantClosure p) → Prop}
    (V : History (retained p d) eligible) (h₀ : V.stage 0 = initialState p d)

include h₀ in
/-- The two chain generators start at the embedded polynomial coordinate
and its translate by one, including on the one-variable seed. -/
theorem history_seed_coordinates :
    (V.run.ep 0 false : U) = coordinate p d 0 ∧
      (V.run.ep 0 true : U) = (coordinate p d 0 : U)-1 := by
  have z : (V.run.ep 0 false : U) = coordinate p d 0 := by
    change ((V.stage 0).marked.endpoint false : U) = _
    rw [h₀]
    rfl
  exact ⟨z, (congrArg (fun x : V.run.domain => (x : U)) (endpoint_obstruction p d V h₀).1).trans
    (congrArg (fun x : U => x-1) z)⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
