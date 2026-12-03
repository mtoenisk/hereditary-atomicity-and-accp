import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalFacts
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedDescent
import HereditaryAtomicity.PrimeCounterexample.MixedRunGeometricNormality

/-! # Final-constant models of all states in the marked tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGluing MixedVerticalSpread
open scoped MixedPrimeAlgebra TensorProduct
attribute [local instance] MvPolynomial.algebraMvPolynomial FractionRing.liftAlgebra

attribute [local instance 2100] MixedAdaptiveTower.FixedSeed.fractionAlgebra
set_option synthInstance.maxHeartbeats 100000
variable {p d ℓ b i : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "S₀" => ring p d ℓ b hl
local notation "Ω₀" => MixedAdaptiveTower.ConstantClosure p
local notation "ι₀" => Option (Fin d)
local notation "U₀" => U p d
local instance stateModelsInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra

variable (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) (v : Geometry hl hb Z)
variable (K : IntermediateField (ZMod p) (MixedAdaptiveTower.ConstantClosure p)) (hK : Z.base.k ≤ K)
    [Algebra K (U p d)] (act : algebraMap K (U p d) = (ambientConstants (Option (Fin d)) (MixedAdaptiveTower.ConstantClosure p)).comp K.val.toRingHom)

local notation "G₀" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "D₀" => MixedCommonImage.Stage K Z.base.A
local notation "R₀" => Seed ι₀ K
local notation "R₁" => Seed ι₀ Ω₀

theorem variables_eq (x : ι₀) :
    letI := stageAlgebra hl K.val.toRingHom act Z.base.A Z.base.inc
    letI := absoluteAlgebra hl Z
    (algebraMap R₀ D₀ (MvPolynomial.X x) : U₀) =
      (algebraMap R₁ G₀ (MvPolynomial.X x) : U₀) := by
  exact (show seedMap ι₀ K.val.toRingHom (MvPolynomial.X x) =
    seedMap ι₀ (RingHom.id Ω₀) (MvPolynomial.X x) from by simp [seedMap])

include hK in
set_option maxHeartbeats 1000000 in
/-- Every intermediate constant model of every chosen state is finite, normal
and generically separable over its own polynomial projection. Intrinsic size agrees
with the absolute model, and the entire size-zero subring is the coefficient field. -/
theorem intermediate_model_facts :
    letI := absoluteAlgebra hl Z
    letI := absoluteFaithful hl Z
    letI := v.normal
    letI := v.finite
    letI := stageAlgebra hl K.val.toRingHom act Z.base.A Z.base.inc
    letI := stageFaithful hl K.val.toRingHom act Z.base.A Z.base.inc
    letI := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
    ∃ (normal : IsIntegrallyClosed D₀) (finite : Module.Finite R₀ D₀),
      letI := normal
      letI := finite
      Algebra.IsSeparable (FractionRing R₀) (FractionRing D₀) ∧
      (∀ a : D₀, size (ι := ι₀) (k := Ω₀) G₀ (intermediateMap K Ω₀ Z.base.A a) =
        size (ι := ι₀) (k := K) D₀ a) ∧
      ∀ a : D₀, a ≠ 0 → size (ι := ι₀) (k := K) D₀ a = 0 → a ∈ (algebraMap K D₀).range := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteTower hl Z
  let := v.normal
  let := v.finite
  let := v.separable
  let := stageAlgebra hl K.val.toRingHom act Z.base.A Z.base.inc
  let := stageFaithful hl K.val.toRingHom act Z.base.A Z.base.inc
  let := stageTower hl K.val.toRingHom act Z.base.A Z.base.inc
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  have : Algebra.IsIntegral K Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : IsDomain (Ω₀ ⊗[K] D₀) := (Z.base.normalDomain_after_intermediate v.integral v.normal K hK
    (fun c => RingHom.congr_fun act c)).1
  let e := finalStageTensor K Ω₀ Z.base.A
  let j := formMap e
  have val (a : D₀) : (j a : U₀) = a := finalStageTensor_old K Ω₀ Z.base.A a
  have one (a : D₀) : e (1 ⊗ₜ[K] a) = j a := rfl
  have comm := formMap_comp_of_variables e fun x => Subtype.ext
    ((val _).trans (variables_eq hl Z K act x))
  obtain ⟨Q,hQ,_⟩ := v.boundary
  obtain ⟨normal,finite,sep,equal,constant⟩ :=
    final_model_facts (k := K) (l := Ω₀) (A := D₀) (B := G₀) j
      (fun a b h => Subtype.ext ((val a).symm.trans
        ((congrArg (fun z : G₀ => (z : U₀)) h).trans (val b)))) e one comm Q hQ
  refine ⟨normal,finite,sep,fun a => ?_,constant⟩
  have eq : (intermediateMap K Ω₀ Z.base.A a : G₀) = j a := Subtype.ext (val a).symm
  rw [eq]
  exact equal a

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
