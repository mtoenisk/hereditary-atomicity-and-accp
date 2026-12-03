import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStart
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

/-! # The fixed polynomial projection throughout the marked tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedGeometricSeed MixedGeometricImage MixedCommonImage IdealEndpointSeed
open scoped IdealEndpointSeed

variable {p d ℓ b : ℕ} [Fact p.Prime] (hl : 0 < ℓ)
  {l : Type} [Field l] (j : l →+* MixedAdaptiveTower.ConstantClosure p) [Algebra l (U p d)]
  (act : algebraMap l (U p d) = (ambientConstants (Option (Fin d)) (MixedAdaptiveTower.ConstantClosure p)).comp j)

local notation "R₀" => MvPolynomial (Option (Fin d)) l
local notation "A₀" => Coordinates (Fin d) (ZMod p) ℓ b
local notation "D₀" => ring p d ℓ b hl

/-- All constant-field models use the same polynomial variables in the common field. -/
def polynomialEmbedding : R₀ →ₐ[l] U p d :=
  ⟨seedMap (Option (Fin d)) j,fun a =>
    (seedMap_constants (Option (Fin d)) (MixedAdaptiveTower.ConstantClosure p) j a).trans
      (RingHom.congr_fun act a).symm⟩

theorem embedding_coordinates (i : Option (Fin d)) :
    polynomialEmbedding j act (MvPolynomial.X i) ∈ ring p d ℓ b hl := by
  refine ⟨algebraMap (MvPolynomial (Option (Fin d)) (ZMod p)) A₀ (MvPolynomial.X i),?_⟩
  rw [Embedded.embed_polynomial]
  simp [polynomialEmbedding,seedMap]

variable (D : Subring (U p d)) (inc : ring p d ℓ b hl ≤ D)

/-- The projection ring for any later arithmetic stage, after adjoining either
the final or the algebraically closed constants. -/
def stagePolynomial : R₀ →ₐ[l] MixedCommonImage.Stage l D :=
  (polynomialEmbedding j act).codRestrict (MixedCommonImage.Stage l D)
    (seed_mem_of_coordinates D (polynomialEmbedding j act) fun i => inc (embedding_coordinates hl j act i))

@[instance_reducible] def stageAlgebra : Algebra R₀ (MixedCommonImage.Stage l D) := (stagePolynomial hl j act D inc).toRingHom.toAlgebra

theorem stageFaithful :
    letI := stageAlgebra hl j act D inc
    FaithfulSMul R₀ (MixedCommonImage.Stage l D) := by
  let := stageAlgebra hl j act D inc
  exact (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ h =>
    seedMap_injective _ j (congrArg (fun z : MixedCommonImage.Stage l D => (z : U p d)) h)

theorem stageTower :
    letI := stageAlgebra hl j act D inc
    IsScalarTower l R₀ (MixedCommonImage.Stage l D) := by
  let := stageAlgebra hl j act D inc
  exact IsScalarTower.of_algebraMap_eq fun a => ((stagePolynomial hl j act D inc).commutes a).symm

/-- The stage's induced algebra action agrees with its embedding in the common field. -/
theorem stageAmbientTower :
    letI := (polynomialEmbedding j act).toRingHom.toAlgebra
    letI := stageAlgebra hl j act D inc
    IsScalarTower R₀ (MixedCommonImage.Stage l D) (U p d) := by
  let := (polynomialEmbedding j act).toRingHom.toAlgebra
  let := stageAlgebra hl j act D inc
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
