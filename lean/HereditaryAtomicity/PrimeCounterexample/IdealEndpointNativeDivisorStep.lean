import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeChronology
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeSheets
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalValues
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntermediateRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRestrictedPole
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsicDescent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedTail

/-! # Dividing and protecting along the actual selected ordinary stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree
  MixedPrincipalSize IdealEndpointGap IdealEndpointGluing IdealEndpointFibreDegrees AffinePerfection MixedAffineFormula
open scoped MixedPrimeAlgebra TensorProduct Polynomial
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance 2100] FixedSeed.fractionAlgebra
set_option synthInstance.maxHeartbeats 100000

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => MarkedSeed.U p d
local instance nativeDivisorStepInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance nativeDivisorStepInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

set_option maxHeartbeats 1600000 in
theorem ordinary_divisor_step (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) (i : ℕ) :
    let Z := (V).state i
    let Y := ((V).round i).selected
    let D := MixedCommonImage.Stage K∞ Z.base.A
    let C := MixedCommonImage.Stage K∞ Y.A
    letI := finalChartAlgebra K∞ Y.inc
    letI : IsIntegrallyClosed D := (final_finite_normal hl hb (V) W.geometric i).1
    letI : IsNoetherianRing D := finalNoetherian hl hb (V) W.geometric i
    let hit (P : Ideal D) := ∃ x ∈ registeredEquations hl hb Z, x≠0 ∧ oldMap K∞ Z.base.A x ∈ P
    (∀ (P : HeightOnePoint D), hit P.val.asIdeal → (P.val.asIdeal.map (algebraMap D C)).IsRadical) ∧
    ∀ (f : D) (g : C) (R : ℕ), f≠0 → g ∣ algebraMap D C f →
      constantValue (W.ordinaryGeometry i) K∞ act g < 1 →
      ((V).round i).B.weights.m*R < ((V).round i).B.weights.m+((V).round i).B.weights.n →
      (∀ P : HeightOnePoint D, f ∈ P.val.asIdeal → hit P.val.asIdeal ∧ affineOrder D P f ≤ R) →
        ∃ z : D, ∃ n : ℕ, z∣f ∧ n≤R ∧ g=algebraMap D C z*(oldMap K∞ Y.A Y.y)^n := by
  let Z := (V).state i
  let B := ((V).round i).B
  let Y := ((V).round i).selected
  let D := MixedCommonImage.Stage K∞ Z.base.A
  let C := MixedCommonImage.Stage K∞ Y.A
  let G := MixedCommonImage.Stage Ω₀ Z.base.A
  let N := MixedCommonImage.Stage Ω₀ Y.A
  let v := W.geometric i
  let w := W.ordinaryGeometry i
  let c := toFinal p (V).C i
  let H := oldMap K∞ Z.base.A Z.base.endpoint
  let t := oldMap K∞ Y.A Y.y
  let F := Y.modelTail K∞ c
  let J := Z.J.map (oldMap K∞ _)
  let τ := (ℓ:ℝ)/16
  let endpointLength := (L₀).degree ((V).e i)
  let alD : Algebra R₀ D := stageAlgebra hl (K∞).val.toRingHom act Z.base.A Z.base.inc
  let alC : Algebra R₀ C := stageAlgebra hl (K∞).val.toRingHom act Y.A Y.next.base.inc
  let := alD
  let := alC
  let := stageFaithful hl (K∞).val.toRingHom act Z.base.A Z.base.inc
  let := stageFaithful hl (K∞).val.toRingHom act Y.A Y.next.base.inc
  let := absoluteAlgebra hl Z
  let := absoluteAlgebra hl Y.next
  let := absoluteFaithful hl Y.next
  let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
  let := absoluteFaithful hl Z
  let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
  let := v.normal
  let := v.finite
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Y.A) := w.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := w.finite
  let := IsScalarTower.of_algebraMap_eq (R := K∞) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  have inc := oldConstants_le («V» := (V)) i
  have newinc : Y.next.base.k ≤ K∞ := le_iSup (V).C i
  obtain ⟨dn,df,ds,sameA,_⟩ := intermediate_model_facts hl hb Z v K∞ inc act
  obtain ⟨cn,cf,_,sameB,_⟩ := intermediate_model_facts hl hb Y.next w K∞ newinc act
  let : IsNoetherianRing D := finalNoetherian hl hb (V) W.geometric i
  let := dn
  let := df
  let : IsIntegrallyClosed C := cn
  let : Module.Finite R₀ C := cf
  let := ds
  let := finalChartAlgebra K∞ Y.inc
  let := finalChartAlgebra Ω₀ Y.inc
  have : IsScalarTower R₀ D C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D C U₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul D C := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ eq => Subtype.ext (congrArg (fun z : C => (z:U₀)) eq))
  obtain ⟨_,_,_,_,_,⟨_,_,_,cert⟩,_,_⟩ := W.selection i
  have hc : (algebraMap K∞ U₀).comp c = (algebraMap Ω₀ U₀).comp Y.K.val.toRingHom := RingHom.ext fun _ => rfl
  obtain ⟨finite,projective,sep⟩ := Y.intermediate_rank K∞ c hc hl cert.1
  let := finite
  let := projective
  let := sep
  have hκ : Set.range ((algebraMap Ω₀ U₀).comp Y.K.val.toRingHom) ⊆ Set.range (algebraMap K∞ U₀) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨c j,RingHom.congr_fun hc j⟩
  have hH : H≠0 := fun eq => Z.base.nonzero (congrArg Subtype.val eq)
  have ht : t≠0 := fun eq => Y.y_ne (congrArg Subtype.val eq)
  have hm := Nat.zero_lt_of_lt B.weights.m_large
  have power := Z.modelPower K∞
  have root := Y.modelRoot K∞ c hc
  have hF := Y.modelTail_degree K∞ c
  let sizeA := size (ι := ι₀) (k := K∞) D
  let sizeB := size (ι := ι₀) (k := K∞) C
  let sizeG := size (ι := ι₀) (k := Ω₀) G
  let sizeN := size (ι := ι₀) (k := Ω₀) N
  let j : D →+* G := (intermediateMap K∞ Ω₀ Z.base.A).toRingHom
  let jj : C →+* N := (intermediateMap K∞ Ω₀ Y.A).toRingHom
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : G => (z:U₀)) h)
  have inj' : Function.Injective jj := fun _ _ h => Subtype.ext (congrArg (fun z : N => (z:U₀)) h)
  have useSheets (P : HeightOnePoint D)
      (hit : ∃ x ∈ registeredEquations hl hb Z, x≠0 ∧ oldMap K∞ Z.base.A x ∈ P.val.asIdeal) :
      ResidueTests (algebraMap D P.val.asIdeal.ResidueField) H (oldMap K∞ Z.base.A B.P.w)
        F B.weights.m B.weights.n ((V).round i).q := by
    exact @FairRun.registered_sheets p d ℓ b _ hl hb hℓb ρ _ a ha W i
      P.val.asIdeal P.val.isPrime P.property.le hit
  constructor
  · intro P hit
    have sheet := useSheets P hit
    apply radical_in_affine_model P.val.asIdeal J (Y.modelChart K∞ hκ) Subtype.val_injective
      H (oldMap K∞ Z.base.A B.P.w) F Y.y_ne hm hl Y.m_eq power hH hF _ sheet
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom D C U₀) t _).trans
      ((congrArg (algebraMap C U₀) root).trans (map_zero _))
  · intro f g R hf hg small degreeBound order
    obtain ⟨v₁,γ,hγ,faith,classes,prim,sizes,ry⟩ := (W.selection i).2.2.2.2.2.2.choose_spec
    obtain ⟨v₂,δ,hδ,faith',classes',prim',sizes',ratio⟩ := restricted_pole_data (A := D) (B := C) (G := G) (C := N) j jj
      inj inj' (fun _ => rfl) sizeA sizeB sizeG sizeN sameA sameB
      t H v₁ γ hγ faith classes prim sizes ry
    obtain ⟨lower,_,_,floor,_⟩ := W.chronology hℓ he hbpow hcop htame i
    have endpointLength_eq : endpointLength = τ*sizeA H :=
      (nativeLength_on_raw hl hb (V) W.geometric i Z.base.endpoint).trans (congrArg (fun t => τ*t) (sameA H))
    change 7/16 < endpointLength/(ℓ:ℝ) at lower
    rw [endpointLength_eq] at lower
    obtain ⟨low,top⟩ := signed_cutoff_thresholds hℓ (by have h := B.weights.m_large; omega)
      B.weights.n_large Y.m_eq lower ratio
    have old (z : D) (hz : z ∈ J) (hn : z≠0) : (ℓ:ℝ)*(τ*sizeA H/ℓ)≤τ*sizeA z := by
      rw [←endpointLength_eq,←constantValue_eq v K∞ act inc z dn df]
      exact constantValue_floor v K∞ act _ floor z hz hn
    have small' := (constantValue_eq w K∞ act newinc g cn cf) ▸ small
    exact selected_component_divisor_of_pole_data (IsScalarTower.toAlgHom D C U₀) Subtype.val_injective
      J t (Y.model_range K∞ hκ) H (oldMap K∞ Z.base.A B.P.w) F hm hl Y.m_eq hF ht hH power root
      v₂ δ hδ faith' classes' prim' sizes' ratio τ _ (by positivity) old low top degreeBound hf
      (fun P h => (order P h).2) (fun P h => useSheets P (order P h).1) g hg small'

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun
