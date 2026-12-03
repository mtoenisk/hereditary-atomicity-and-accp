import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeValues
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRawGeometry
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedOrder

/-! # The marked length and radical ideals on the final constant models -/

noncomputable section
set_option maxHeartbeats 1000000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedGeometricSeed MixedCommonImage MixedPrincipalSize MixedDivisorDegree
  MixedPoints IdealEndpointGluing
open scoped MixedPrimeAlgebra TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b i : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance finalValuesInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i} (v : Geometry hl hb Z)
    (K : IntermediateField (ZMod p) (ConstantClosure p)) [Algebra K (U p d)]
    (act : algebraMap K (U p d) = (ambientConstants (Option (Fin d)) (ConstantClosure p)).comp K.val.toRingHom)
local notation "D₀" => MixedCommonImage.Stage K Z.base.A
local notation "G₀" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "R₀" => Seed ι₀ K

def constantValue (z : D₀) : ℝ :=
  letI := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  markedValue v (intermediateMap K Ω₀ Z.base.A z)

theorem constantValue_eq (inc : Z.base.k ≤ K) (z : D₀) :
    letI := stageAlgebra hl K.val.toRingHom act Z.base.A Z.base.inc
    letI := stageFaithful hl K.val.toRingHom act Z.base.A Z.base.inc
    ∀ (_ : IsIntegrallyClosed D₀) (_ : Module.Finite R₀ D₀),
      constantValue v K act z = ((ℓ:ℝ)/16)*size (ι := ι₀) (k := K) D₀ z := by
  obtain ⟨_,_,_,same,_⟩ := intermediate_model_facts hl hb Z v K inc act
  intro _ _
  exact congrArg (fun t : ℝ => ((ℓ:ℝ)/16)*t) (same z)

include v act in
theorem radical_at_constants (inc : Z.base.k ≤ K) {J : Ideal Z.base.A}
    (red : (J.map (oldMap Ω₀ Z.base.A)).IsRadical) :
    (J.map (oldMap K Z.base.A)).IsRadical := by
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  have : Algebra.IsIntegral K Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  have : IsDomain (Ω₀ ⊗[K] D₀) := (Z.base.normalDomain_after_intermediate v.integral v.normal K inc
    (fun c => RingHom.congr_fun act c)).1
  let e := finalStageTensor K Ω₀ Z.base.A
  apply radical_of_geometric_equiv e
  rw [Ideal.map_map]
  have acts : (e.toRingHom.comp (Algebra.TensorProduct.includeRight :
      D₀ →ₐ[K] Ω₀ ⊗[K] D₀).toRingHom).comp (oldMap K Z.base.A) = oldMap Ω₀ Z.base.A :=
    RingHom.ext fun x => Subtype.ext (finalStageTensor_old K Ω₀ Z.base.A (oldMap K Z.base.A x))
  rwa [acts]

theorem constantValue_floor {J : Ideal Z.base.A} (μ : ℝ)
    (floor : ∀ z ∈ J.map (oldMap Ω₀ Z.base.A), z≠0 → μ≤markedValue v z) :
    ∀ z ∈ J.map (oldMap K Z.base.A), z≠0 → μ≤constantValue v K act z := by
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  let f := intermediateMap K Ω₀ Z.base.A
  intro z hz hn
  have contains := Ideal.mem_map_of_mem f.toRingHom hz
  rw [Ideal.map_map] at contains
  exact floor _ contains (fun eq => hn (Subtype.ext (congrArg (fun t : G₀ => (t:U₀)) eq)))

variable {V : IdealEndpointAdaptiveTower.Run p (retained p d ℓ b hl hb) hl}
    (vs : ∀ i, Geometry hl hb (V.state i))
local notation "K∞" => FinalConstants p V.C
local instance finalValuesInstance2 : Algebra K∞ U₀ := (V.unionRing.subtype.comp V.scalar).toAlgebra
local instance finalValuesInstance3 : Algebra (Seed ι₀ K∞) U₀ := finalPolynomialAlgebra hl hb V

theorem oldConstants_le (i : ℕ) : (V.state i).base.k ≤ K∞ := by
  rw [V.final_constants_eq]
  exact le_iSup V.constants i

theorem ambientLength_eq (i : ℕ) (z : V.finalModels (known_coordinates hl hb V) i) :
    (nativeLength hl hb V vs).degree (V.finalModelsEquiv (known_coordinates hl hb V)
      (CharTwoCounterexample.StageUnion.inclusion _ i z)) =
      constantValue (vs i) K∞ (final_action hl hb V) z := by
  let (j : ℕ) : FaithfulSMul (Seed ι₀ K∞) (V.finalModels (known_coordinates hl hb V) j) := finalFaithful hl hb V j
  let (j : ℕ) : IsIntegrallyClosed (V.finalModels (known_coordinates hl hb V) j) := (final_finite_normal hl hb V vs j).1
  let (j : ℕ) : Module.Finite (Seed ι₀ K∞) (V.finalModels (known_coordinates hl hb V) j) := (final_finite_normal hl hb V vs j).2
  exact (V.markedLength_stage (known_coordinates hl hb V) i z).trans
    (constantValue_eq (vs i) K∞ (final_action hl hb V) (oldConstants_le (V := V) i) z
      (final_finite_normal hl hb V vs i).1 (final_finite_normal hl hb V vs i).2).symm

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
