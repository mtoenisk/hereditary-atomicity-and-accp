import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStateModels
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunModels

/-! # The native marked length on the arithmetic tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedGeometricSeed MixedGeometricImage MixedCommonImage MixedPoints
  MixedPrincipalSize MixedDivisorDegree
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] (hl : 0<ℓ) (hb : 1<b)
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local notation "S₀" => ring p d ℓ b hl
local notation "u₀" => retained p d ℓ b hl hb
local instance nativeLengthInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra

variable (V : IdealEndpointAdaptiveTower.Run p (retained p d ℓ b hl hb) hl)
local notation "k∞" => FinalConstants p V.C
local notation "R₀" => Seed ι₀ k∞
local instance nativeLengthInstance2 : Algebra k∞ U₀ := (V.unionRing.subtype.comp V.scalar).toAlgebra

theorem final_action : algebraMap k∞ U₀ = (ambientConstants ι₀ Ω₀).comp (k∞).val.toRingHom :=
  RingHom.ext fun _ => rfl

@[instance_reducible] def finalPolynomialAlgebra : Algebra R₀ U₀ :=
  (polynomialEmbedding (k∞).val.toRingHom (final_action hl hb V)).toRingHom.toAlgebra

/-- Every slope variable lies in the distinguished seed, including the lone
variable when there are no transverse coordinates. -/
theorem known_coordinates :
    letI := finalPolynomialAlgebra hl hb V
    ∀ z : R₀, algebraMap R₀ U₀ z ∈ Algebra.adjoin k∞ (V.ring 0 : Set U₀) :=
  seed_mem_of_coordinates (V.ring 0) (polynomialEmbedding (k∞).val.toRingHom (final_action hl hb V))
    fun i => (V.state 0).base.inc (embedding_coordinates hl (k∞).val.toRingHom (final_action hl hb V) i)

local instance nativeLengthInstance3 : Algebra R₀ U₀ := finalPolynomialAlgebra hl hb V
local notation "G₀" => V.finalModels (known_coordinates hl hb V)

theorem finalFaithful (i : ℕ) : FaithfulSMul R₀ (G₀ i) :=
  stageFaithful hl (k∞).val.toRingHom (final_action hl hb V) (V.ring i) (V.state i).base.inc

@[instance_reducible] def finalCoefficients (i : ℕ) : Algebra k∞ (G₀ i) :=
  inferInstanceAs (Algebra k∞ (MixedCommonImage.Stage k∞ (V.ring i)))

theorem finalTower (i : ℕ) :
    letI := finalCoefficients hl hb V i
    IsScalarTower k∞ R₀ (G₀ i) :=
  stageTower hl (k∞).val.toRingHom (final_action hl hb V) (V.ring i) (V.state i).base.inc

theorem final_finite_normal (v : ∀ i, Geometry hl hb (V.state i)) (i : ℕ) :
    IsIntegrallyClosed (G₀ i) ∧ Module.Finite R₀ (G₀ i) := by
  have inc : (V.state i).base.k ≤ k∞ := by
    rw [V.final_constants_eq]
    exact le_iSup V.constants i
  obtain ⟨normal,finite,_⟩ := intermediate_model_facts hl hb (V.state i) (v i)
    k∞ inc (final_action hl hb V)
  exact ⟨normal,finite⟩

theorem finalNoetherian (v : ∀ i, Geometry hl hb (V.state i)) (i : ℕ) : IsNoetherianRing (G₀ i) := by
  let : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb V v i).2
  exact Algebra.FiniteType.isNoetherianRing R₀ (G₀ i)

variable (v : ∀ i, Geometry hl hb (V.state i))
local instance nativeLengthInstance4 (i : ℕ) : FaithfulSMul R₀ (G₀ i) := finalFaithful hl hb V i

/-- The one arithmetic length used for hereditary atomicity and the marked
common divisor argument. -/
def nativeLength : NonnegativeAdditiveLength V.unionRing := by
  let (i : ℕ) : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb V v i).2
  let (i : ℕ) : IsIntegrallyClosed (G₀ i) := (final_finite_normal hl hb V v i).1
  exact V.markedLength (known_coordinates hl hb V)

/-- In native normalization every raw function has its absolute normalized
principal size multiplied by precisely ℓ/16. -/
theorem nativeLength_on_raw (i : ℕ) (a : V.ring i) :
    letI := absoluteAlgebra hl (V.state i)
    letI := absoluteFaithful hl (V.state i)
    letI := (v i).normal
    letI := (v i).finite
    (nativeLength hl hb V v).degree (V.intoUnion i a) =
      ((ℓ:ℝ)/16)*size (ι := ι₀) (k := Ω₀) (MixedCommonImage.Stage Ω₀ (V.state i).base.A) (oldMap Ω₀ (V.state i).base.A a) := by
  have inc : (V.state i).base.k ≤ k∞ := by
    rw [V.final_constants_eq]
    exact le_iSup V.constants i
  obtain ⟨_,_,_,same,_⟩ := intermediate_model_facts hl hb (V.state i) (v i)
    k∞ inc (final_action hl hb V)
  let (i : ℕ) : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb V v i).2
  let (i : ℕ) : IsIntegrallyClosed (G₀ i) := (final_finite_normal hl hb V v i).1
  have h := V.markedLength_stage (known_coordinates hl hb V) i (oldMap k∞ (V.ring i) a)
  exact h.trans (congrArg (fun x : ℝ => ((ℓ:ℝ)/16)*x) (same _).symm)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
