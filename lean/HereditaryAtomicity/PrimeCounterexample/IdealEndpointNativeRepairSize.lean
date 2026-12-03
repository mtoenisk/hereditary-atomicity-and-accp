import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRepair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedDescent

/-! # Marked minima and the affine gap on the actual repair model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedCommonImage MixedGeometricSeed MixedPrincipalSize MixedDivisorDegree
  IdealEndpointGluing MixedCommonBoundary CharTwoCounterexample BalancedCover MixedBalanced
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {p d ℓ b i : ℕ} [Fact p.Prime] (hl : 0<ℓ) (hb : 1<b)
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local notation "S₀" => ring p d ℓ b hl
local notation "R₀" => Seed ι₀ Ω₀
local instance nativeRepairSizeInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i} {P : Refinement Z.base}
    (v : Geometry hl hb Z) (w : Geometry hl hb (Z.after hl P))
local notation "G₀" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "N₀" => MixedCommonImage.Stage Ω₀ P.ring

local instance afterRepairAlgebra : Algebra R₀ (MixedCommonImage.Stage Ω₀ (Z.after hl P).base.A) :=
  absoluteAlgebra hl (Z.after hl P)
local instance afterRepairFaithful : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ (Z.after hl P).base.A) :=
  absoluteFaithful hl (Z.after hl P)

/-- Choosing a repair preserves every marked minimum on its actual affine
ring and forces every function of size at most one into the literal old ring. -/
theorem repair_size_facts {f : Z.base.A} {L : ℕ} (model : RepairModel hl hb Z P v f L) :
    letI := absoluteAlgebra hl Z
    letI := absoluteFaithful hl Z
    letI := v.normal
    letI := v.finite
    letI : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteAlgebra hl (Z.after hl P)
    letI : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteFaithful hl (Z.after hl P)
    letI : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ P.ring) := w.normal
    letI : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := w.finite
    letI := finalChartAlgebra Ω₀ P.inc
    let sizeA := size (ι := ι₀) (k := Ω₀) G₀
    let sizeB := size (ι := ι₀) (k := Ω₀) N₀
    (∀ z : N₀, sizeB z≤1 → (z:U₀) ∈ G₀) ∧
      ∀ (J : Ideal G₀) (μ : ℝ), (∀ a ∈ J, a≠0 → μ≤sizeA a) →
        ∀ z ∈ J.map (algebraMap G₀ N₀), z≠0 → μ≤sizeB z := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteAlgebra hl (Z.after hl P)
  let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteFaithful hl (Z.after hl P)
  let := v.normal
  let := v.finite
  let := v.separable
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ P.ring) := w.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := w.finite
  let := finalChartAlgebra Ω₀ P.inc
  have : FaithfulSMul G₀ N₀ := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun z : N₀ => (z:U₀)) e))
  have : IsScalarTower R₀ G₀ N₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := oldMap Ω₀ Z.base.A f
  let C := FactorCover.Ring g (p*L-smallExponent p L) (smallExponent p L)
  obtain ⟨step,⟨e⟩,dom,norm,fin,faith,floor⟩ := model
  let : IsDomain C := dom
  let : IsIntegrallyClosed C := norm
  let : Module.Finite R₀ C := fin
  let : FaithfulSMul R₀ C := faith
  obtain ⟨_,_,_,_,_,_,tower,_,_,_,_,_,gap⟩ := step
  have : IsScalarTower R₀ G₀ C := tower
  constructor
  · intro z hz
    have eq := MixedOrdinaryExcess.size_equiv (e.symm.restrictScalars R₀) z
    obtain ⟨a,ha⟩ := gap (e.symm z) (eq.trans_le hz)
    have ha' : algebraMap G₀ N₀ a = z := by simpa using congrArg e ha
    exact (congrArg (fun u : N₀ => (u:U₀)) ha') ▸ a.property
  · intro J μ old z hz hn
    let z' := e.symm z
    have hz' := Ideal.mem_map_of_mem e.symm.toRingHom hz
    rw [Ideal.map_map,show e.symm.toRingHom.comp (algebraMap G₀ N₀) = algebraMap G₀ C from
      RingHom.ext e.symm.commutes] at hz'
    have h := floor J μ old z' hz' ((map_ne_zero_iff _ e.symm.injective).mpr hn)
    have eq := MixedOrdinaryExcess.size_equiv (e.symm.restrictScalars R₀) z
    exact h.trans_eq eq

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
