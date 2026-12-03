import HereditaryAtomicity.PrimeCounterexample.MixedLiteralSeed
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Geometric integrality of the literal finite-constant seed -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

open scoped TensorProduct
variable (p d : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (d+1)
local notation "S" => ring p d
local notation "k" => (⊥ : IntermediateField (ZMod p) Ω)

/-- The seed over the bottom intermediate field has polynomial scalar
extension, for the coefficient action used by its actual arithmetic model. -/
theorem tensor_domain [Algebra k S] : IsDomain (Ω ⊗[k] S) := by
  let e := IntermediateField.botEquiv (ZMod p) Ω
  let F := (MvPolynomial.mapEquiv J e.toRingEquiv).trans (equiv p d)
  let η : MvPolynomial J k ≃ₐ[k] S := AlgEquiv.ofRingEquiv (f := F) (by
    intro c
    obtain ⟨z,hz⟩ := e.symm.surjective c
    let i := e.symm.toRingHom
    exact hz ▸ RingHom.congr_fun (Subsingleton.elim ((F.toRingHom.comp MvPolynomial.C).comp i)
      ((algebraMap k S).comp i)) z)
  let L := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[k] Ω) η.symm
  let E := L.toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv k Ω).toRingEquiv
  exact E.injective.isDomain E.toRingHom

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
