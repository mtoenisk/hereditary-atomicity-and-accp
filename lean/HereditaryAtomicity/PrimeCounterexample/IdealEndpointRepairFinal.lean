import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalValues
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalBalancedRadical

/-! # All repair tests on the final arithmetic coefficient ring -/

noncomputable section
set_option maxHeartbeats 1000000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedGeometricSeed MixedCommonImage MixedPrincipalSize
  MixedDivisorDegree IdealEndpointGluing MixedBalanced CharTwoCounterexample BalancedCover
open scoped MixedPrimeAlgebra TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b i : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance repairFinalInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i} {P : Refinement Z.base}
    (v : Geometry hl hb Z) (w : Geometry hl hb (Z.after hl P))
    (K : IntermediateField (ZMod p) (ConstantClosure p)) [Algebra K (U p d)]
    (act : algebraMap K (U p d) = (ambientConstants (Option (Fin d)) (ConstantClosure p)).comp K.val.toRingHom)
local notation "D" => MixedCommonImage.Stage K Z.base.A
local notation "C" => MixedCommonImage.Stage K P.ring
local notation "N" => MixedCommonImage.Stage Ω₀ P.ring

theorem repair_final_facts (inc : Z.base.k ≤ K) (hℓ : 16≤ℓ) (x : U₀) (h : Served hl hb Z P v x) :
    letI := finalChartAlgebra K P.inc
    (∀ J : Ideal D, J.IsRadical → (J.map (algebraMap D C)).IsRadical) ∧
      (∀ z : C, constantValue w K act z<1 → (z:U₀) ∈ D) := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteAlgebra hl (Z.after hl P)
  let := absoluteFaithful hl (Z.after hl P)
  obtain ⟨_,_,f,_,L,pr,model,hL,g,_,acts,im⟩ := h
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  have : Algebra.IsIntegral K Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : IsDomain (Ω₀ ⊗[K] D) := (Z.base.normalDomain_after_intermediate v.integral v.normal K inc
    (fun c => RingHom.congr_fun act c)).1
  have : IsDomain (Ω₀ ⊗[K] C) := ((Z.after hl P).base.normalDomain_after_intermediate w.integral w.normal K inc
    (fun c => RingHom.congr_fun act c)).1
  let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteAlgebra hl (Z.after hl P)
  let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteFaithful hl (Z.after hl P)
  let := v.normal
  let := v.finite
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ P.ring) := w.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := w.finite
  let n := smallExponent p L
  let m := p*L-n
  obtain ⟨hc,hh,ht,_⟩ := smallExponent_spec (Fact.out : p.Prime) pr hL
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  have hm : 0<m := by dsimp only [m]; omega
  have hn : 0<n := by omega
  have hs : m+n=p*L := by dsimp only [m]; omega
  have hd : p∣m+n := hs ▸ dvd_mul_right p L
  have hpm : ¬p∣m := fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (Nat.coprime_mul_iff_left.mp hc).1 ((Nat.dvd_add_right h).mp hd)
  have gap := (repair_size_facts hl hb v w model).1
  have hdom := model.2.2.choose
  refine ⟨balanced_radical_at_constants K Ω₀ P.inc p f hm hn hpm hd g acts im hdom,?_⟩
  intro z hz
  apply mem_final_stage_of_mem_absolute K Ω₀ P.inc
  apply gap (intermediateMap K Ω₀ P.ring z)
  change ((ℓ:ℝ)/16)*size (ι := ι₀) (k := Ω₀) N (intermediateMap K Ω₀ P.ring z) < 1 at hz
  have hℓ' : (16:ℝ)≤ℓ := by exact_mod_cast hℓ
  by_contra! high
  nlinarith [mul_nonneg (show 0≤(ℓ:ℝ)/16-1 by linarith) (zero_le_one.trans high.le)]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
