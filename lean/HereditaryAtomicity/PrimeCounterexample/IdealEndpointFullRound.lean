import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativePostFacts
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeDivisorStep
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPostCutoff

/-! # The complete ordinary-then-repair divisor step in the same tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap IdealEndpointGluing AffinePerfection MixedAffineFormula CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b i j : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance fullRoundInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance fullRoundInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local notation "act" => final_action hl hb W.run

set_option maxHeartbeats 1200000 in
theorem FairRun.full_divisor_step (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) (i : ℕ) :
    let Z := (V).state i
    let Y := ((V).round i).selected
    let D := MixedCommonImage.Stage K∞ Z.base.A
    let N := MixedCommonImage.Stage K∞ ((V).ring (i+1))
    let inc := Subalgebra.inclusion (Algebra.adjoin_mono ((V).increasing (Nat.le_succ i))) (R := K∞)
    letI : IsIntegrallyClosed D := (final_finite_normal hl hb (V) W.geometric i).1
    letI : IsNoetherianRing D := finalNoetherian hl hb (V) W.geometric i
    let hit (P : Ideal D) := ∃ x ∈ registeredEquations hl hb Z, x≠0 ∧ oldMap K∞ Z.base.A x ∈ P
    (∀ (P : HeightOnePoint D), hit P.val.asIdeal → (P.val.asIdeal.map inc.toRingHom).IsRadical) ∧
    ∀ (f : D) (g : N) (R : ℕ), f≠0 → g ∣ inc f →
      constantValue (W.geometric (i+1)) K∞ act g < 1 →
      ((V).round i).B.weights.m*R < ((V).round i).B.weights.m+((V).round i).B.weights.n →
      (∀ P : HeightOnePoint D, f ∈ P.val.asIdeal → hit P.val.asIdeal ∧ affineOrder D P f ≤ R) →
        ∃ z : D, ∃ n : ℕ, z∣f ∧ n≤R ∧ (g:U₀)=(z:U₀)*(Y.y:U₀)^n := by
  let Z := (V).state i
  let Y := ((V).round i).selected
  let Z' := (V).state (i+1)
  let D := MixedCommonImage.Stage K∞ Z.base.A
  let C := MixedCommonImage.Stage K∞ Y.A
  let N := MixedCommonImage.Stage K∞ Z'.base.A
  let w := W.ordinaryGeometry i
  let v' := W.geometric (i+1)
  let cn := (V).ordinary_le_next i
  let ci : C ≤ N := Algebra.adjoin_mono cn
  let dc : D ≤ C := Algebra.adjoin_mono Y.inc
  let : Algebra R₀ C := stageAlgebra hl (K∞).val.toRingHom act Y.A Y.next.base.inc
  let : Algebra R₀ N := stageAlgebra hl (K∞).val.toRingHom act Z'.base.A Z'.base.inc
  let : Algebra C N := finalChartAlgebra K∞ cn
  have : IsScalarTower R₀ C N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨cNorm,_,_⟩ := intermediate_model_facts hl hb Y.next w K∞ (le_iSup (V).C i) act
  obtain ⟨_,nFin,_⟩ := intermediate_model_facts hl hb Z' v' K∞ (oldConstants_le («V» := (V)) (i+1)) act
  let : IsIntegrallyClosed D := (final_finite_normal hl hb (V) W.geometric i).1
  let : IsNoetherianRing D := finalNoetherian hl hb (V) W.geometric i
  let : IsIntegrallyClosed C := cNorm
  let : Module.Finite R₀ N := nFin
  have : Module.Finite C N := .of_restrictScalars_finite R₀ _ _
  have integral : (Subalgebra.inclusion ci).toRingHom.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  obtain ⟨red,divisor⟩ := W.ordinary_divisor_step hℓ he hbpow hcop htame i
  obtain ⟨preserve,contract⟩ := W.post_facts hℓ i
  constructor
  · intro P hit
    let g : D →+* C := (Subalgebra.inclusion dc).toRingHom
    let h : C →+* N := (Subalgebra.inclusion ci).toRingHom
    have ok : ((P.val.asIdeal.map g).map h).IsRadical := preserve _ (red P hit)
    rw [Ideal.map_map g h] at ok
    exact ok
  · intro f g R hf hg hs deg order
    let g₀ : C := ⟨g,contract g hs⟩
    have hg₀ : g₀ ∣ Subalgebra.inclusion dc f := dvd_of_integral_inclusion ci integral hg
    have hn : g₀ ≠ 0 := by
      intro h
      have hzero : g=0 := Subtype.ext (congrArg (fun x : C => (x:U₀)) h)
      have hz := zero_dvd_iff.mp (hzero ▸ hg)
      exact hf (Subtype.ext (congrArg (fun x : N => (x:U₀)) hz))
    have := IsScalarTower.of_algebraMap_eq (R := K∞) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
    have hn' : intermediateMap K∞ Ω₀ Y.A g₀ ≠ 0 :=
      fun eq => hn (Subtype.ext (congrArg (fun z : MixedCommonImage.Stage Ω₀ Y.A => (z:U₀)) eq))
    have eq : constantValue v' K∞ act g = constantValue w K∞ act g₀ :=
      markedValue_mono w v' cn (intermediateMap K∞ Ω₀ Y.A g₀) hn'
    obtain ⟨z,n,hz,hr,hd⟩ := divisor f g₀ R hf hg₀ (eq ▸ hs) deg order
    exact ⟨z,n,hz,hr,congrArg (fun x : C => (x:U₀)) hd⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
