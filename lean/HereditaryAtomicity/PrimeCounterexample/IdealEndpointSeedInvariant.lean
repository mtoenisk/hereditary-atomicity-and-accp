import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedLiteralFacts
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStageProjection
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStartGeometry

/-! # Initialization of the marked tower over its actual affine seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower IdealEndpointSeed MixedGeometricSeed MixedCommonImage MixedDivisorDegree
open scoped MixedPrimeAlgebra IdealEndpointSeed

variable {p d ℓ b : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "Ω₀" => ConstantClosure p
local notation "S₀" => ring p d ℓ b hl
local notation "U₀" => U p d
local notation "R₀" => MvPolynomial (Option (Fin d)) Ω₀
private local instance : Algebra Ω₀ U₀ := (ambientConstants (Option (Fin d)) Ω₀).toAlgebra

private theorem absolute_constant : algebraMap Ω₀ U₀ =
    (ambientConstants (Option (Fin d)) Ω₀).comp (RingHom.id Ω₀) := RingHom.ext fun _ => rfl

@[instance_reducible] def absoluteAlgebra {i : ℕ} (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) :
    Algebra R₀ (MixedCommonImage.Stage Ω₀ Z.base.A) :=
  stageAlgebra hl (RingHom.id Ω₀) absolute_constant Z.base.A Z.base.inc

theorem absoluteFaithful {i : ℕ} (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) :
    letI := absoluteAlgebra hl Z
    FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ Z.base.A) :=
  stageFaithful hl (RingHom.id Ω₀) absolute_constant Z.base.A Z.base.inc

theorem absoluteTower {i : ℕ} (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) :
    letI := absoluteAlgebra hl Z
    IsScalarTower Ω₀ R₀ (MixedCommonImage.Stage Ω₀ Z.base.A) :=
  stageTower hl (RingHom.id Ω₀) absolute_constant Z.base.A Z.base.inc

/-- Each state takes its polynomial action by restriction of the fixed coordinate
embedding. The original pair, the transverse tuple and the exponent are unchanged. -/
abbrev Geometry {i : ℕ} (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) : Type :=
  letI := absoluteAlgebra hl Z
  letI := absoluteFaithful hl Z
  Z.Geometry (retained p d ℓ b hl hb) (ideal p d ℓ b hl hb) (Option (Fin d))

variable {a : ℕ}

/-- For every characteristic and every number of transverse variables, the
literal arithmetic seed satisfies all inductive absolute and arithmetic inputs. -/
theorem initial_geometry (ha : 0 < a) (hℓb : ℓ ≤ p^a) (hcop : (p^a).Coprime ℓ)
    (htame : ¬p ∣ ℓ) :
    let b := p^a
    let hb : 1 < b := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
    let Z := initial p d ℓ b hl hb hℓb
    Nonempty (Geometry hl hb Z) := by
  dsimp only
  let b := p^a
  have hb : 1 < b := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  let Z := initial p d ℓ b hl hb hℓb
  let D := ring p d ℓ b hl
  let I := ideal p d ℓ b hl hb
  let G := MixedCommonImage.Stage Ω₀ Z.base.A
  let j := RingHom.id Ω₀
  have act : algebraMap Ω₀ U₀ = (ambientConstants (Option (Fin d)) Ω₀).comp j := RingHom.ext fun _ => rfl
  let c := algebraMap (ZMod p) Ω₀
  let := stageAlgebra hl j act Z.base.A Z.base.inc
  let := stageFaithful hl j act Z.base.A Z.base.inc
  obtain ⟨normal,finite,free,_,separable,smooth,reduced,⟨Q,unique,pole,_⟩,_,_⟩ :=
    Embedded.seed_stage_facts (σ := Fin d) c j hl act ha hℓb hcop htame
  let : IsIntegrallyClosed G := normal
  let : Module.Finite R₀ G := finite
  let : Module.Free R₀ G := free
  let : Algebra.Smooth Ω₀ G := smooth
  have fixed : Z.fixedIdeal I = I := by
    change I.map (RingHom.id D) = I
    exact Ideal.map_id I
  have red : (I.map (oldMap Ω₀ D)).IsRadical := by
    rw [show I = (markedIdeal (Parameters (Fin d) (ZMod p)) ℓ b).map (equiv p d ℓ b hl hb).toRingHom
      from (image_ideal p d ℓ b hl hb).symm]
    exact reduced
  change Nonempty (Geometry hl hb Z)
  have localSmooth (P : PrimeSpectrum G) : Algebra.IsSmoothAt Ω₀ P.asIdeal :=
    Algebra.FormallySmooth.comp Ω₀ G (Localization.AtPrime P.asIdeal)
  have prefixEq : Z.fixedIdeal I = Ideal.span {(1:Z.base.A)}*Z.J := by
    rw [Ideal.span_singleton_one,Ideal.top_mul]
    exact fixed
  exact ⟨⟨normal,finite,inferInstance,separable,fun P _ => localSmooth P,
    geometric_initial p d ℓ b hl hb hℓb,projection p d ℓ b hl hb,
    fixed.symm ▸ red,red,⟨1,one_ne_zero,prefixEq⟩,
    Q,unique,pole⟩⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
