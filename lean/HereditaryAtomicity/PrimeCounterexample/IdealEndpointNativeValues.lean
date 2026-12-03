import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeLength
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRun
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeOrdinarySize
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRepairSize
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChronologicalFloor

/-! # Pole values on successive literal marked models -/

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedCommonImage MixedGeometricSeed MixedPrincipalSize
  MixedDivisorDegree IdealEndpointGap IdealEndpointGluing
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local notation "R₀" => Seed ι₀ Ω₀
local notation "S₀" => ring p d ℓ b hl
local instance nativeValuesInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra

variable {j i : ℕ} {Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i}
    {Z' : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ j}

def markedValue (v : Geometry hl hb Z) (z : MixedCommonImage.Stage Ω₀ Z.base.A) : ℝ :=
  letI := absoluteAlgebra hl Z
  letI := absoluteFaithful hl Z
  letI := v.normal
  letI := v.finite
  ((ℓ:ℝ)/16)*size (ι := ι₀) (k := Ω₀) _ z

theorem markedValue_mono (v : Geometry hl hb Z) (w : Geometry hl hb Z')
    (inc : Z.base.A ≤ Z'.base.A) (z : MixedCommonImage.Stage Ω₀ Z.base.A) (hn : z≠0) :
    letI := finalChartAlgebra Ω₀ inc
    markedValue w (algebraMap (MixedCommonImage.Stage Ω₀ Z.base.A) _ z) = markedValue v z := by
  let G := MixedCommonImage.Stage Ω₀ Z.base.A
  let N := MixedCommonImage.Stage Ω₀ Z'.base.A
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteAlgebra hl Z'
  let := absoluteFaithful hl Z'
  let := v.normal
  let := v.finite
  let := w.normal
  let := w.finite
  let := finalChartAlgebra Ω₀ inc
  have : FaithfulSMul G N := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun a : N => (a : U₀)) e))
  have : IsScalarTower R₀ G N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite G N := .of_restrictScalars_finite R₀ _ _
  exact congrArg (fun t : ℝ => ((ℓ:ℝ)/16)*t) (MixedSizeTower.size_algebraMap (ι := ι₀) (k := Ω₀) G N z hn)

variable {hℓb : ℓ ≤ b} {ρ : Type} [Fintype ρ] {a : ρ → ring p d ℓ b hl}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    {requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i), Finset (Z.base.A →+* (ConstantClosure p))}
    (W : FairRun hl hb hℓb a ha requests)
local notation "V" => W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

def FairRun.ordinaryGeometry (i : ℕ) : Geometry hl hb ((V).round i).selected.next :=
  (W.selection i).2.2.2.2.2.2.choose

theorem FairRun.ordinaryValue (i : ℕ) (c : ((V).round i).selected.A) (hn : c≠0) :
    (L₀).degree ((V).ordinaryIntoUnion i c) =
      markedValue (W.ordinaryGeometry i) (oldMap Ω₀ _ c) := by
  let inc := (V).ordinary_le_next i
  let x := Subring.inclusion inc c
  have eq := nativeLength_on_raw hl hb (V) W.geometric (i+1) x
  exact eq.trans (markedValue_mono (W.ordinaryGeometry i) (W.geometric (i+1)) inc
    (oldMap Ω₀ _ c) (fun he => hn (Subtype.ext (congrArg (fun v : MixedCommonImage.Stage Ω₀ _ => (v:U₀)) he))))

theorem FairRun.ordinary_bounds (i : ℕ) :
    let Z := (V).state i
    let B := ((V).round i).B
    let Y := ((V).round i).selected
    (((B.weights.m+B.weights.n : ℕ):ℝ)*(L₀).degree ((V).ratio i) =
      ((V).round i).q*(L₀).degree ((V).e i)) ∧
    ∀ μ : ℝ, 0≤μ →
      (∀ z ∈ Z.J.map (oldMap Ω₀ _), z≠0 → μ≤markedValue (W.geometric i) z) →
      ∀ z ∈ Y.J'.map (oldMap Ω₀ _), z≠0 →
        (1-(B.weights.m:ℝ)/(B.weights.m+B.weights.n:ℕ))*μ ≤ markedValue (W.ordinaryGeometry i) z := by
  let Y := ((V).round i).selected
  let Z := (V).state i
  let v := W.geometric i
  let w := W.ordinaryGeometry i
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteAlgebra hl Y.next
  let := absoluteFaithful hl Y.next
  let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
  let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
  let := v.normal
  let := v.finite
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Y.A) := w.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := w.finite
  obtain ⟨ratio,floor⟩ := ordinary_size_facts hl hb v Y w (W.selection i).2.2.2.2.2.2.choose_spec
  constructor
  · have hY := W.ordinaryValue i Y.y (fun e => Y.y_ne (congrArg Subtype.val e))
    have hH := nativeLength_on_raw hl hb (V) W.geometric i Z.base.endpoint
    have scale (M q τ x y : ℝ) (eq : M*x=q*y) : M*(τ*x)=q*(τ*y) := by
      calc
        _ = τ*(M*x) := by ring
        _ = τ*(q*y) := congrArg (fun z => τ*z) eq
        _ = _ := by ring
    exact (congrArg (fun x : ℝ => ((((V).round i).B.weights.m+((V).round i).B.weights.n : ℕ):ℝ)*x) hY).trans
      ((scale _ _ ((ℓ:ℝ)/16) _ _ ratio).trans
        (congrArg (fun x : ℝ => (((V).round i).q:ℝ)*x) hH).symm)
  · exact fun μ hμ => floor ((ℓ:ℝ)/16) μ (by positivity) hμ

theorem FairRun.repair_bounds (i : ℕ) (μ : ℝ) (_hμ : 0 ≤ μ)
    (old : ∀ z ∈ ((V).round i).selected.J'.map (oldMap Ω₀ _), z≠0 →
      μ ≤ markedValue (W.ordinaryGeometry i) z) :
    ∀ z ∈ ((V).state (i+1)).J.map (oldMap Ω₀ _), z≠0 → μ ≤ markedValue (W.geometric (i+1)) z := by
  let Y := ((V).round i).selected
  let P := (V).post i
  suffices rec : ∀ w : Geometry hl hb (Y.next.after hl P),
      ∀ z ∈ (Y.next.after hl P).J.map (oldMap Ω₀ _), z≠0 → μ ≤ markedValue w z by
    have transported : ∀ w : Geometry hl hb ((V).state (i+1)),
        ∀ z ∈ ((V).state (i+1)).J.map (oldMap Ω₀ _), z≠0 → μ ≤ markedValue w z := by
      rw [(V).next_eq i]
      exact rec
    exact transported (W.geometric (i+1))
  cases job : W.job i with
  | none =>
    have hid : P = Refinement.identity _ := W.idle i job
    rw [hid,Stage.after_identity]
    exact fun _ => old
  | some x =>
    obtain ⟨w₀,_,_,f,_,L,_,model,_⟩ := W.served i x job
    intro w
    let := absoluteAlgebra hl Y.next
    let := absoluteFaithful hl Y.next
    let := absoluteAlgebra hl (Y.next.after hl P)
    let := absoluteFaithful hl (Y.next.after hl P)
    let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteAlgebra hl Y.next
    let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := absoluteFaithful hl Y.next
    let : Algebra (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteAlgebra hl (Y.next.after hl P)
    let : FaithfulSMul (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := absoluteFaithful hl (Y.next.after hl P)
    let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Y.A) := w₀.normal
    let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Y.A) := w₀.finite
    let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ P.ring) := w.normal
    let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) := w.finite
    let : Algebra (MixedCommonImage.Stage Ω₀ Y.A) (MixedCommonImage.Stage Ω₀ P.ring) := finalChartAlgebra Ω₀ P.inc
    let J := Y.J'.map (oldMap Ω₀ Y.A)
    have hs : 0<((ℓ:ℝ)/16) := by positivity
    obtain ⟨_,hh⟩ := repair_size_facts hl hb w₀ w model
    have hx := hh J (μ/((ℓ:ℝ)/16)) (fun z hz hn => (div_le_iff₀ hs).mpr
      (by simpa only [markedValue,mul_comm] using old z hz hn))
    have he : (Y.next.after hl P).J.map (oldMap Ω₀ _) = J.map
        (algebraMap (MixedCommonImage.Stage Ω₀ Y.A) (MixedCommonImage.Stage Ω₀ P.ring)) := by
      let f : Y.A →+* P.ring := Subring.inclusion P.inc
      let u := oldMap Ω₀ P.ring
      let g := oldMap Ω₀ Y.A
      let h := algebraMap (MixedCommonImage.Stage Ω₀ Y.A) (MixedCommonImage.Stage Ω₀ P.ring)
      change (Y.J'.map f).map u = (Y.J'.map g).map h
      exact (Ideal.map_map f u).trans (Ideal.map_map g h).symm
    rw [he]
    intro z hz hn
    change μ ≤ ((ℓ:ℝ)/16)*size (ι := ι₀) (k := Ω₀) (MixedCommonImage.Stage Ω₀ P.ring) z
    exact (div_le_iff₀ hs).mp (hx z hz hn) |>.trans_eq (mul_comm _ _)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
