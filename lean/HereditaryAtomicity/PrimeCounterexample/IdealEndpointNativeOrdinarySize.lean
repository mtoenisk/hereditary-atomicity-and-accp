import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeFloor
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointModelEquation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryInvariant

/-! # The ratio size and marked minimum on the selected absolute model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedGeometricSeed MixedCommonImage MixedPrincipalSize MixedDivisorDegree
  IdealEndpointGluing IdealEndpointGap
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
variable {p d ℓ b i : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local notation "S₀" => ring p d ℓ b hl
local notation "R₀" => Seed ι₀ Ω₀
local notation "u₀" => retained p d ℓ b hl hb
local notation "I₀" => ideal p d ℓ b hl hb
local instance nativeOrdinarySizeInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra

variable {Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i} (v : Geometry hl hb Z)
  {B : Prepared Z.base (retained p d ℓ b hl hb)} {q Δ} (Y : Selected Z B q Δ) (w : Geometry hl hb Y.next)
local notation "G₀" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "N₀" => MixedCommonImage.Stage Ω₀ Y.A
local notation "J₀" => Z.J.map (oldMap Ω₀ Z.base.A)
local notation "J₁" => Y.J'.map (oldMap Ω₀ Y.A)

local instance ordinarySizeNextAlgebra : Algebra R₀ (MixedCommonImage.Stage Ω₀ Y.next.base.A) :=
  absoluteAlgebra hl Y.next
local instance ordinarySizeNextFaithful : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ Y.next.base.A) :=
  absoluteFaithful hl Y.next

/-- For the two rings of any realized ordinary transition, the signed place
forces the exact ratio size and the fractional lower bound for the residual
ideal, at any positive normalization of the size. -/
theorem ordinary_size_facts (signed : letI := absoluteAlgebra hl Z
    letI := absoluteFaithful hl Z
    letI : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
    letI : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
    Y.signedPole v w) :
    letI := absoluteAlgebra hl Z
    letI := absoluteFaithful hl Z
    letI : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
    letI : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
    letI := v.normal
    letI := v.finite
    letI : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Y.A) := w.normal
    letI : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := w.finite
    let H := oldMap Ω₀ Z.base.A Z.base.endpoint
    let y := oldMap Ω₀ Y.A Y.y
    let sizeA := size (ι := ι₀) (k := Ω₀) G₀
    let sizeB := size (ι := ι₀) (k := Ω₀) N₀
    ((B.weights.m+B.weights.n : ℕ):ℝ)*sizeB y=q*sizeA H ∧
      ∀ τ μ : ℝ, 0<τ → 0≤μ → (∀ a ∈ J₀, a≠0 → μ ≤ τ*sizeA a) →
        ∀ z ∈ J₁, z≠0 → (1-(B.weights.m:ℝ)/(B.weights.m+B.weights.n:ℕ))*μ ≤ τ*sizeB z := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
  let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
  let := v.normal
  let := v.finite
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Y.A) := w.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := w.finite
  let := finalChartAlgebra Ω₀ Y.inc
  have : FaithfulSMul G₀ N₀ := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun z : N₀ => (z : U₀)) e))
  have : IsScalarTower R₀ G₀ N₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower G₀ N₀ U₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite G₀ N₀ := .of_restrictScalars_finite R₀ _ _
  let H := oldMap Ω₀ Z.base.A Z.base.endpoint
  let y := oldMap Ω₀ Y.A Y.y
  let sizeA := size (ι := ι₀) (k := Ω₀) G₀
  let sizeB := size (ι := ι₀) (k := Ω₀) N₀
  have h : SignedNewtonPole (algebraMap G₀ N₀) H y B.weights.m B.weights.n q sizeA sizeB := signed
  have hκ : Set.range ((algebraMap Ω₀ U₀).comp Y.K.val.toRingHom) ⊆ Set.range (algebraMap Ω₀ U₀) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  have witness := h
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := witness
  refine ⟨hr,fun τ μ hτ hμ old => ?_⟩
  exact IdealEndpointGluing.SignedNewtonPole.ideal_floor (IsScalarTower.toAlgHom G₀ N₀ U₀) Subtype.val_injective J₀ y (Y.model_range Ω₀ hκ)
    J₁ (Y.modelRecurrence Ω₀) H (oldMap Ω₀ Z.base.A B.P.w) (Y.modelTail Ω₀ Y.K.val.toRingHom)
    (Nat.zero_lt_of_lt B.weights.m_large) hl Y.m_eq (Y.modelTail_degree Ω₀ _)
    (fun e => Y.y_ne (congrArg Subtype.val e)) (fun e => Z.base.nonzero (congrArg Subtype.val e))
    (Z.modelPower Ω₀) (Y.modelRoot Ω₀ Y.K.val.toRingHom rfl) (length (ι := ι₀) (k := Ω₀) G₀)
    sizeB τ μ hτ hμ (MixedSizeTower.size_algebraMap G₀ N₀) h old

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
