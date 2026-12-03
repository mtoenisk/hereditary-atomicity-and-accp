import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedTensor
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState

/-! # Geometric integrality of the initialized arithmetic marked state -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open IdealEndpointSeed MixedAdaptiveTower MixedGeometricSeed
open scoped TensorProduct MixedPrimeAlgebra

variable (p d ℓ b : ℕ) [Fact p.Prime] (hℓ : 0 < ℓ) (hb : 1 < b)
local notation "Ω" => ConstantClosure p
local notation "A" => ring p d ℓ b hℓ
local notation "B" => Coordinates (Fin d) (ZMod p) ℓ b
local notation "k" => (⊥ : IntermediateField (ZMod p) Ω)

private local instance : Algebra (ConstantClosure p) (U p d) :=
  (ambientConstants (Option (Fin d)) (ConstantClosure p)).toAlgebra

/-- The bottom intermediate coefficient field is the prime field. Transport
the coordinate seed by that field equivalence before taking its tensor product,
so the scalar action agrees with the actual initialized raw state. -/
theorem geometric_initial (hlb : ℓ ≤ b) : (initial p d ℓ b hℓ hb hlb).base.geometricallyIntegral := by
  let Z := (initial p d ℓ b hℓ hb hlb).base
  let : Algebra k A := Z.coefficientAlgebra
  let e := IntermediateField.botEquiv (ZMod p) Ω
  let φ : Polynomial (Parameters (Fin d) k) ≃+* Polynomial (Parameters (Fin d) (ZMod p)) :=
    Polynomial.mapEquiv (MvPolynomial.mapEquiv (Fin d) e.toRingEquiv)
  have hx : φ.toRingHom Polynomial.X = Polynomial.X :=
    Polynomial.map_X (MvPolynomial.mapEquiv (Fin d) e.toRingEquiv).toRingHom
  have eqn : (equation (Parameters (Fin d) k) ℓ b).map φ.toRingHom =
      equation (Parameters (Fin d) (ZMod p)) ℓ b := by
    simp only [equation,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_sub,map_pow,hx]
  let F := (AdjoinRoot.mapRingEquiv (R := Polynomial (Parameters (Fin d) k))
    (S := Polynomial (Parameters (Fin d) (ZMod p))) φ (equation _ ℓ b) (equation _ ℓ b) (Associated.of_eq eqn)).trans (equiv p d ℓ b hℓ hb)
  let η : Coordinates (Fin d) k ℓ b ≃ₐ[k] A := AlgEquiv.ofRingEquiv (f := F) (by
    intro c
    obtain ⟨z,hz⟩ := e.symm.surjective c
    let j := e.symm.toRingHom
    exact hz ▸ RingHom.congr_fun
      (Subsingleton.elim ((F.toRingHom.comp (algebraMap k (Coordinates (Fin d) k ℓ b))).comp j)
        ((algebraMap k A).comp j)) z)
  let E := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[k] Ω) η.symm
  let : IsDomain (Ω ⊗[k] Coordinates (Fin d) k ℓ b) := seedTensor_domain (Fin d) k Ω hℓ hb
  exact E.injective.isDomain E.toRingHom

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
