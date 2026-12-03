import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryInvariant
import HereditaryAtomicity.PrimeCounterexample.MixedScheduledSelection

/-! # Native finite preparation of marked ordinary rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm IsDedekindDomain
  IdealEndpointGluing IdealEndpointSeed MixedGeometricSeed MixedCommonImage MixedRoundPreparation
  MixedConstantChoice
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra WithZero Polynomial nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance 2100] FixedSeed.fractionAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

variable {p d ℓ b i : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "Ω₀" => ConstantClosure p
local notation "S₀" => ring p d ℓ b hl
local notation "U₀" => U p d
local notation "ι₀" => Option (Fin d)
local notation "R₀" => MvPolynomial ι₀ Ω₀
local notation "u₀" => retained p d ℓ b hl hb
local notation "I₀" => ideal p d ℓ b hl hb
private local instance : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) (v : Geometry hl hb Z)
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A
variable {ρ : Type} [Fintype ρ] (a : ρ → ring p d ℓ b hl) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)


set_option pp.sorrySource true in
/-- The arithmetic selections retain both tag and divisor registrations, the
tame Newton side at their own old place, and a genuine successor witness. -/
def OrdinaryGood (marks : Finset (Z.base.A →+* ConstantClosure p)) (R : Round Z (retained p d ℓ b hl hb)) : Prop := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let : Algebra R₀ (MixedCommonImage.Stage Ω₀ R.selected.A) := absoluteAlgebra hl R.selected.next
  let : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ R.selected.A) := absoluteFaithful hl R.selected.next
  exact marks ⊆ R.B.J ∧ R.B.J = baseLabels a ha Z.base R.B.request ∧ TagBound Z R.B ∧
    R.B.weights.m*ℓ < R.B.weights.m+R.B.weights.n ∧ v.newton R.B R.q ∧
    (∃ z : Z.base.A, z ≠ 0 ∧ Z.fixedIdeal I₀ = Ideal.span {z}*Z.J ∧
      R.selected.certifiesGeometry (Z.fixedIdeal I₀) z) ∧
      ∃ w : Geometry hl hb R.selected.next, R.selected.signedPole v w

set_option maxHeartbeats 1200000 in
theorem prepare_ordinary (marks : Finset (Z.base.A →+* ConstantClosure p)) (hℓb : ℓ ≤ b) (htame : ¬p ∣ ℓ) :
    ∃ (B : Prepared Z.base u₀) (q : ℕ) (Δ : MvPolynomial (Fin 4) Ω₀),
      B.weights.m = ℓ*q ∧ IdealEndpointTaggedSpecialization.labelPeriod B.P Z.base.k ∣ q ∧ Δ ≠ 0 ∧
      UniformEntin B.P Z.base.k B.weights.m B.weights.n ∧
      ∀ Y : Selected Z B q Δ, OrdinaryGood hl hb Z v a ha marks ⟨B,q,Δ,Y⟩ ∧ Nonempty (Geometry hl hb Y.next) := by
  let : Algebra.FiniteType ℤ S₀ := finite_type p d ℓ b hl hb
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteTower hl Z
  let := v.normal
  let := v.finite
  let := v.flat
  let := v.separable
  let := v.finitePresentation
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing Ω₀ G
  let D := (polynomialEmbedding (p := p) (d := d) (RingHom.id Ω₀) (RingHom.ext fun _ => rfl))
  let := D.toRingHom.toAlgebra
  let := stageAmbientTower hl (RingHom.id Ω₀) (RingHom.ext fun _ => rfl) Z.base.A Z.base.inc
  let Q := v.boundary.choose
  let w := markedBoundaryVal (τ := ι₀) (κ := Ω₀) Q
  let request (T : Tags Z.base.A) : Requests Z.base :=
    ⟨(exists_generator_bound hl T v.projection).choose,(boundaryPole G Q (oldMap Ω₀ Z.base.A Z.base.endpoint)).natAbs,0,marks⟩
  obtain ⟨z,hz,hpre⟩ := v.markedPrefix
  have ht : parameter p d ℓ b hl hb ≠ 0 := fun e => parameter_ne p d ℓ b hl hb (congrArg Subtype.val e)
  obtain ⟨B,q,Δ,hmk,hj,hg,_,_,_,hm,hper,_,_,hprot,side,hΔ,all⟩ :=
    exists_prepared_geometry (P₀ := R₀) Z u₀ a ha request htame w v.boundary.choose_spec.2
      v.integral v.smooth I₀ (parameter p d ℓ b hl hb) z hl.ne' ht hz (power p d ℓ b hl hb hℓb)
        v.fixed hpre 0 ℓ (fun _ => 0)
  have htag : TagBound Z B := by
    intro W j hj'
    rw [hg]
    exact (exists_generator_bound hl B.T v.projection).choose_spec W j hj'
  refine ⟨B,q,Δ,hm,hper,hΔ,B.uniformEntin,fun Y => ?_⟩
  let : Algebra R₀ (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
  let : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
  have tower : letI := finalChartAlgebra Ω₀ Y.inc
               IsScalarTower R₀ G (MixedCommonImage.Stage Ω₀ Y.A) := by
    let := finalChartAlgebra Ω₀ Y.inc
    exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨w,hs⟩ := Y.next_invariant_with_pole v tower hl htag side hz hpre (all Y)
  exact ⟨⟨hmk,hj,htag,hprot,side,⟨z,hz,hpre,all Y⟩,w,hs⟩,⟨w⟩⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
