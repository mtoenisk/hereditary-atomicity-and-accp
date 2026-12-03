import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeValues
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunFibres

/-! # The surviving pole and the uniform marked floor on the scheduled union -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedCommonImage MixedGeometricSeed MixedPrincipalSize
  MixedDivisorDegree IdealEndpointGap IdealEndpointGluing IdealEndpointSeed
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => MarkedSeed.U p d
local instance nativeChronologyInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    {requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (MarkedSeed.ring p d ℓ b hl) ℓ i), Finset (Z.base.A →+* (ConstantClosure p))}
    (W : FairRun hl hb hℓb a ha requests)
local notation "V" => W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

private def seedMeasures {Z : IdealEndpointAdaptiveTower.Stage p (MarkedSeed.ring p d ℓ b hl) ℓ 0}
    (v : Geometry hl hb Z) : Prop :=
  markedValue v (oldMap Ω₀ Z.base.A Z.base.endpoint)/(ℓ:ℝ)=1/2 ∧
  (∀ z ∈ Z.J.map (oldMap Ω₀ Z.base.A), z≠0 → (ℓ:ℝ)/2≤markedValue v z) ∧
  ∀ z : MixedCommonImage.Stage Ω₀ Z.base.A, z≠0 → ¬IsUnit z → (ℓ:ℝ)/2≤markedValue v z

private theorem initial_measures {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) :
    ∀ v : Geometry hl hb (initial p d ℓ b hl hb hℓb), seedMeasures v := by
  subst b
  let Z := initial p d ℓ (p^e) hl hb hℓb
  intro v
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Z.base.A) := v.normal
  let : Module.Finite (Seed ι₀ Ω₀) (MixedCommonImage.Stage Ω₀ Z.base.A) := v.finite
  let j := RingHom.id Ω₀
  let c := algebraMap (ZMod p) Ω₀
  have act : algebraMap Ω₀ U₀ = (ambientConstants ι₀ Ω₀).comp j := RingHom.ext fun _ => rfl
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,size8⟩,floor,nonunit⟩ := Embedded.seed_stage_facts
    (σ := Fin d) c j hl act he hℓb hcop htame
  have size_eq : size (ι := ι₀) (k := Ω₀) (MixedCommonImage.Stage Ω₀ Z.base.A)
      (oldMap Ω₀ Z.base.A Z.base.endpoint) = 8 := size8
  refine ⟨?_,?_,nonunit⟩
  · change ((ℓ:ℝ)/16)*size (ι := ι₀) (k := Ω₀) (MixedCommonImage.Stage Ω₀ Z.base.A)
      (oldMap Ω₀ Z.base.A Z.base.endpoint)/(ℓ:ℝ)=1/2
    rw [size_eq]
    field_simp [Nat.cast_ne_zero.mpr hl.ne']
    norm_num
  · change ∀ z ∈ (ideal p d ℓ (p^e) hl hb).map _, z≠0 → _
    rw [←image_ideal]
    exact floor

private theorem seed_measures {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ) (htame : ¬p∣ℓ) :
    seedMeasures (W.geometric 0) := by
  suffices all : ∀ v : Geometry hl hb ((V).state 0), seedMeasures v by exact all _
  rw [W.start]
  exact initial_measures he hbpow hcop htame

theorem seed_values {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ) (htame : ¬p∣ℓ) :
    (L₀).degree ((V).e 0)/(ℓ:ℝ)=1/2 ∧
      ∀ z ∈ ((V).state 0).J.map (oldMap Ω₀ _), z≠0 → (ℓ:ℝ)/2≤markedValue (W.geometric 0) z := by
  obtain ⟨start,minimal,_⟩ := W.seed_measures he hbpow hcop htame
  exact ⟨(congrArg (fun t : ℝ => t/(ℓ:ℝ)) (nativeLength_on_raw hl hb (V) W.geometric 0 _)).trans start,minimal⟩

theorem seed_nonunit {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ) (htame : ¬p∣ℓ) :
    ∀ z : MixedCommonImage.Stage Ω₀ ((V).state 0).base.A, z≠0 → ¬IsUnit z →
      (ℓ:ℝ)/2 ≤ markedValue (W.geometric 0) z := (W.seed_measures he hbpow hcop htame).2.2

private def tagDegree (i : ℕ) := ((V).round i).B.weights.m
private def totalDegree (i : ℕ) := ((V).round i).B.weights.m + ((V).round i).B.weights.n
private def endpointSize (i : ℕ) := (L₀).degree ((V).e i)/(ℓ:ℝ)

private theorem tag_pos (i : ℕ) : 0 < W.tagDegree i := Nat.zero_lt_of_lt ((V).round i).B.weights.m_large
private theorem total_pos (i : ℕ) : 0 < W.totalDegree i := Nat.add_pos_left (W.tag_pos i) _

private theorem endpoint_step (i : ℕ) : W.endpointSize (i+1)=W.endpointSize i-
    W.endpointSize i*(W.tagDegree i:ℝ)/(W.totalDegree i:ℝ) :=
  marked_pole_step L₀ (H := (V).e i) (H' := (V).e (i+1)) (y := (V).ratio i)
    (ℓ := ℓ) (m := W.tagDegree i) (M := W.totalDegree i) (q := ((V).round i).q)
    hl.ne' (W.total_pos i).ne' ((V).round i).selected.m_eq ((V).ratio_ne_zero i)
    (fun hh => ((V).state (i+1)).base.nonzero (congrArg (fun z : (V).unionRing => (z : U₀)) hh))
    ((V).split i) (W.ordinary_bounds i).1

private theorem ratio_pos (i : ℕ) (lower : 7/16<W.endpointSize i) : 0<(L₀).degree ((V).ratio i) := by
  have hq : 0<((V).round i).q := Nat.pos_of_ne_zero fun h => (W.tag_pos i).ne'
    (((V).round i).selected.m_eq.trans ((congrArg (fun t : ℕ => ℓ*t) h).trans (Nat.mul_zero ℓ)))
  have h : 0 < W.endpointSize i := lt_trans (by norm_num) lower
  have hn : 0 < (L₀).degree ((V).e i) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hl)).mp h
  have hr : 0 < (((V).round i).q:ℝ)*(L₀).degree ((V).e i) := mul_pos (Nat.cast_pos.mpr hq) hn
  have positive : 0 < (W.totalDegree i:ℝ)*(L₀).degree ((V).ratio i) := hr.trans_eq (W.ordinary_bounds i).1.symm
  exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (W.total_pos i) : (0:ℝ)<W.totalDegree i)).mp positive

private theorem propagate (ℓ : ℕ) (m M : ℕ → ℕ) (τ : ℕ → ℝ)
    (hm : ∀ i, 0<m i) (hloss : ∀ i, 2^(i+4)*m i<M i) (h₀ : τ 0=1/2)
    (step : ∀ i, τ (i+1)=τ i-τ i*(m i:ℝ)/(M i:ℝ))
    (P Q : ℕ → ℝ → Prop) (seed : P 0 ((ℓ:ℝ)/2))
    (ordinary : ∀ i u, 0≤u → P i u → Q i ((1-(m i:ℝ)/(M i:ℝ))*u))
    (repair : ∀ i u, 0≤u → Q i u → P (i+1) u) (i : ℕ) :
    7/16<τ i ∧ τ i≤1/2 ∧ P i ((ℓ:ℝ)*τ i) ∧ Q i ((ℓ:ℝ)*τ (i+1)) := by
  let e (j : ℕ) := 16*τ j
  have first : e 0=8 := by norm_num [e,h₀]
  have next (j : ℕ) : e (j+1)=e j-e j*m j/M j := by
    dsimp only [e]
    rw [step]
    ring
  have bounds (j : ℕ) : 7/16<τ j ∧ τ j≤1/2 := by
    obtain ⟨⟨lo,hi⟩,_⟩ := CurveSchedule.endpoint_budget m M e first hm hloss next j
    dsimp only [e] at lo hi
    have pos : 0<1/(2:ℝ)^j := by positivity
    constructor <;> linarith
  have pos (j : ℕ) : 0≤(ℓ:ℝ)*τ j := mul_nonneg (Nat.cast_nonneg ℓ) (by linarith [(bounds j).1])
  have weight (j : ℕ) : (1-(m j:ℝ)/(M j:ℝ))*((ℓ:ℝ)*τ j) = (ℓ:ℝ)*τ (j+1) := by
    rw [step]
    ring
  have after (j : ℕ) (h : P j ((ℓ:ℝ)*τ j)) : Q j ((ℓ:ℝ)*τ (j+1)) :=
    (weight j) ▸ ordinary j _ (pos j) h
  have before (j : ℕ) : P j ((ℓ:ℝ)*τ j) := by
    induction j with
    | zero => simpa only [h₀,mul_one_div] using seed
    | succ j ih => exact repair j _ (pos (j+1)) (after j ih)
  exact ⟨(bounds i).1,(bounds i).2,before i,after i (before i)⟩

private def stageBound (i : ℕ) (μ : ℝ) : Prop :=
  ∀ z ∈ ((V).state i).J.map (oldMap Ω₀ ((V).state i).base.A), z≠0 → μ≤markedValue (W.geometric i) z

private def ratioBound (i : ℕ) (μ : ℝ) : Prop :=
  ∀ z ∈ ((V).round i).selected.J'.map (oldMap Ω₀ ((V).round i).selected.A), z≠0 → μ≤markedValue (W.ordinaryGeometry i) z

private theorem nextLower (i : ℕ) (u : ℝ) (hu : 0≤u) (h : W.stageBound i u) :
    W.ratioBound i ((1-(W.tagDegree i:ℝ)/(W.totalDegree i:ℝ))*u) :=
  (W.ordinary_bounds i).2 u hu h

private theorem nextStart (i : ℕ) (u : ℝ) (hu : 0≤u) (h : W.ratioBound i u) : W.stageBound (i+1) u :=
  W.repair_bounds i u hu h

theorem chronology (_hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) (i : ℕ) :
    let τ := fun j => (L₀).degree ((V).e j)/(ℓ:ℝ)
    7/16<τ i ∧ τ i≤1/2 ∧ 0<(L₀).degree ((V).ratio i) ∧
      (∀ z ∈ ((V).state i).J.map (oldMap Ω₀ _), z≠0 →
        (ℓ:ℝ)*τ i ≤ markedValue (W.geometric i) z) ∧
      ∀ z ∈ ((V).round i).selected.J'.map (oldMap Ω₀ _), z≠0 →
        (ℓ:ℝ)*τ (i+1) ≤ markedValue (W.ordinaryGeometry i) z := by
  have start := W.seed_values he hbpow hcop htame
  have result := propagate ℓ W.tagDegree W.totalDegree W.endpointSize W.tag_pos
    (fun j => ((V).round j).B.weights.loss) start.1 W.endpoint_step W.stageBound W.ratioBound
    start.2 W.nextLower W.nextStart i
  exact ⟨result.1,result.2.1,W.ratio_pos i result.1,result.2.2⟩

theorem raw_floor (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) (i : ℕ) (c : (V).stage i) (hn : c≠0) (hc : c ∈ (V).markedIdealAt i) :
    (5:ℝ)*ℓ/16 ≤ (L₀).degree (c : (V).unionRing) := by
  obtain ⟨z,hz,hzc⟩ := (Ideal.mem_map_iff_of_surjective _ ((V).stageEquiv i).surjective).mp hc
  subst c
  obtain ⟨t,_,_,floor,_⟩ := W.chronology hℓ he hbpow hcop htame i
  have nz : oldMap Ω₀ ((V).ring i) z ≠ 0 := fun eq => hn (Subtype.ext
    (Subtype.ext (congrArg (fun x : MixedCommonImage.Stage Ω₀ ((V).ring i) => (x : U₀)) eq)))
  exact (scaled_repair_threshold hl t (floor _ (Ideal.mem_map_of_mem _ hz) nz)).trans_eq
    (nativeLength_on_raw hl hb (V) W.geometric i z).symm

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun
