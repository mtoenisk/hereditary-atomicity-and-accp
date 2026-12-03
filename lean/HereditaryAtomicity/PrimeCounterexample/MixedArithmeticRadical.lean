import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointRadical
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantDescent

/-! # Descent of the marked hypersurface to the physical arithmetic stages -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
open MixedCommonImage
open scoped TensorProduct
variable {p s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} (Z : State p S i)
local notation "Ω" => ConstantClosure p

theorem State.radical_of_geometric (tensor : Z.geometricallyIntegral) (z : Z.A)
    (h : IsRadical (oldMap Ω Z.A z)) : IsRadical z := by
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  have : IsDomain (Ω ⊗[Z.k] Z.A) := tensor
  have : Algebra.IsIntegral Z.k Ω := Algebra.IsIntegral.tower_top (ZMod p)
  let e := stageEquiv Ω Z.k Z.A
  apply isRadical_iff_span_singleton.mpr
  apply IdealEndpointGluing.radical_of_geometric_equiv e
  rw [Ideal.map_span,Set.image_singleton]
  apply isRadical_iff_span_singleton.mp
  have he : e (1 ⊗ₜ[Z.k] z) = oldMap Ω Z.A z :=
    Subtype.ext (stageEquiv_one_tmul Ω Z.k Z.A z)
  change IsRadical (e (1 ⊗ₜ[Z.k] z))
  rw [he]
  exact h

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
