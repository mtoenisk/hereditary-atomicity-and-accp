import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAbsoluteHalves
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedRefinementDivisors
import HereditaryAtomicity.PrimeCounterexample.MixedProtectedSeed

/-! # The two initial divisors throughout the selected geometric history -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree MixedDivisorMarking
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] {S : Subring U}
    (F : FixedSeed p S s) (u : Fin s → S)
local notation "Ω" => ConstantClosure p
local notation "R₀" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)

theorem refinement_divisors {i : ℕ} (Z : Adaptive.State p S i) {job : Option U} (Y : Choice Z u job)
    (old : F.Witness Z.toBase u) (model : preparationModel F u Z old Y.prepared Y.before Y.finiteBefore) :
    let := F.ambientSeed
    MixedAdaptiveTower.Run.RefinementDivisorRound (F.fixedCarrier Z.toBase)
      (F.fixedCarrier (Z.afterPreparation Y.prepared Y.before Y.finiteBefore)) := by
  let := F.ambientSeed
  rw [afterPreparation_eq]
  rcases model with eq | ⟨f,L,h⟩
  · rw [eq]
    exact F.refinement_of_identity Z.toBase
  · exact F.refinement_of_balanced_model u _ old h

/-- Both the vacant fair slot and the chosen étale repair preserve a reduced seed fibre. -/
theorem preparation_seed_radical {i : ℕ} (Z : Adaptive.State p S i) {job : Option U} (Y : Choice Z u job)
    (old : F.Witness Z.toBase u) (model : preparationModel F u Z old Y.prepared Y.before Y.finiteBefore)
    (z : T) (hz : IsRadical (F.primePolynomialMap Z.toBase z)) :
    IsRadical (F.primePolynomialMap (Z.afterPreparation Y.prepared Y.before Y.finiteBefore) z) := by
  rw [afterPreparation_eq]
  rcases model with eq | ⟨f,L,h⟩
  · rw [eq,Refinement.enlarge_id]
    exact hz
  · exact F.balanced_seed_radical u _ old h z hz

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
