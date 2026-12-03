import HereditaryAtomicity.PrimeCounterexample.MixedRunGeometricNormality
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.ThirdParty.RiemannRoch.Basic

/-! # The full constant field of the mixed union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedPoints
open scoped TensorProduct
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "K" => FinalConstants p V.C

/-- No additional algebraic constants appear in the fraction field of the
directed union. The field is the union of the arithmetic coefficient fields. -/
theorem full_constants (normal : IsIntegrallyClosed V.unionRing)
    (geometric : IsDomain (AlgebraicClosure K ⊗[K] V.unionRing)) :
    FunctionField.IsFullConstantField K (FractionRing V.unionRing) := by
  let := normal
  let := geometric
  refine ⟨fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := (MixedEmbeddedStage.fraction_full_constants_of_geometricDomain
    (A := V.unionRing) (L := AlgebraicClosure K) x).mp hx
  exact ⟨c,hc.symm⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run
