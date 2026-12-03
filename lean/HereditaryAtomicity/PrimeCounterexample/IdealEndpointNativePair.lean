import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeOrder
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFullRound
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeSurvival
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunCutoff

/-! # The distinguished pair in the actual hereditarily atomic marked union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap MixedAffineFormula MixedZeroOrders AffinePerfection IdealEndpointSeed
  IdealEndpointPair Factorization CharTwoCounterexample CharTwoCounterexample.StageUnion
  CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra Classical
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => MarkedSeed.U p d
local instance nativePairInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance nativePairInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local instance nativePairInstance3 : Algebra R₀ U₀ := finalPolynomialAlgebra hl hb W.run
local notation "G₀" => W.run.finalModels (known_coordinates hl hb W.run)
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric
local notation "I₀" => ideal p d ℓ b hl hb
local notation "t₀" => parameter p d ℓ b hl hb
local notation "s₀" => root p d ℓ b hl hb

local instance nativePairInstance4 (i : ℕ) : IsNoetherianRing (G₀ i) := finalNoetherian hl hb (V) W.geometric i
local instance nativePairInstance5 (i : ℕ) : FaithfulSMul R₀ (G₀ i) := finalFaithful hl hb (V) i
local instance nativePairInstance6 (i : ℕ) : IsIntegrallyClosed (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).1
local instance nativePairInstance7 (i : ℕ) : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).2

set_option maxHeartbeats 1400000 in
theorem no_maximal_common_divisor (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e)
    (hcop : b.Coprime ℓ) (htame : ¬p∣ℓ) :
    let t := (V).seedIntoUnion t₀
    let s := (V).seedIntoUnion s₀
    BadResidualPair t s ∧ (∀ c, ¬ IsMaximalCommonDivisor ({t,s} : Finset (V).unionRing) c) ∧
      ¬ IsStronglyAtomicDomain (V).unionRing ∧ ¬ IsWeakACCP (V).unionRing ∧
      ∀ z : (V).unionRing, z∣t ∧ z∣s ↔ ∃ I : Finset ℕ, Associated z (∏ i ∈ I,(V).ratio i) := by
  let h := known_coordinates hl hb (V)
  let τ : ℝ := (ℓ:ℝ)/16
  let ambient := fun a => τ*MixedUnionSize.ambient G₀ a
  let t := Subring.inclusion ((V).state 0).base.inc t₀
  let s := Subring.inclusion ((V).state 0).base.inc s₀
  have hn : t≠0 := fun eq => parameter_ne p d ℓ b hl hb (congrArg Subtype.val eq)
  have sn : s≠0 := (map_ne_zero_iff _ (Subring.inclusion_injective _)).mpr (root_ne hl hb)
  have span : ((V).state 0).J=Ideal.span {t,s} := by
    rw [←W.initial_ideal,Stage.fixedIdeal,ideal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have endpoint : ((V).state 0).base.endpoint=t := by
    change ((V).state 0).base.endpoint = Subring.inclusion ((V).state 0).base.inc t₀
    rw [W.start]
    rfl
  have seed := (W.seed_values he hbpow hcop htame).1
  rw [Run.e,endpoint] at seed
  apply (V).classified_pair_of_seed_cutoff h L₀ t s hn sn span endpoint
    (fun i => ⟨i,le_rfl,W.stages_radical i⟩) (fun i => (W.chronology hℓ he hbpow hcop htame i).2.2.1)
    (seed.trans_lt (by norm_num)) _ ambient _ ℓ _
  · intro c nonzero nonunit
    have := IsScalarTower.of_algebraMap_eq (R := K∞) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
    let f := intermediateMap K∞ Ω₀ ((V).ring 0)
    have hn : f c≠0 := fun eq => nonzero (Subtype.ext (congrArg (fun z : MixedCommonImage.Stage Ω₀ ((V).ring 0) => (z:U₀)) eq))
    have eq := ambientLength_eq W.geometric 0 c
    have nunit : ¬IsUnit (f c) := by
      intro hu
      have hz : markedValue (W.geometric 0) (f c)=0 := by
        let := absoluteAlgebra hl ((V).state 0)
        let := absoluteFaithful hl ((V).state 0)
        let := (W.geometric 0).finite
        let := (W.geometric 0).normal
        exact mul_eq_zero_of_right _ ((length (ι := ι₀) (k := Ω₀) _).map_unit _ hu)
      exact nonunit ((W.zero_integral _ nonzero (eq.trans hz)).isUnit nonzero)
    have hlow := W.seed_nonunit he hbpow hcop htame _ hn nunit
    have hℓ' : (16:ℝ)≤ℓ := by exact_mod_cast hℓ
    exact (show (1:ℝ)≤ℓ/2 by linarith).trans (hlow.trans_eq eq.symm)
  · intro x
    exact congrArg (fun t : ℝ => τ*t) (MixedUnionSize.ambient_in_union G₀ (((V).finalModelsEquiv h).symm x))
  · let f₀ : G₀ 0 := oldMap K∞ ((V).ring 0) t
    apply DivisorCutoff.interleaved_of_normal_integral_steps
    · intro i; infer_instance
    · intro i; exact MixedUnionSize.integral_inclusion G₀ (Nat.le_succ i)
    · intro i x y hx hy
      change τ*MixedUnionSize.ambient G₀ (((x*y : G₀ i) : U₀)) =
        τ*MixedUnionSize.ambient G₀ (x:U₀) + τ*MixedUnionSize.ambient G₀ (y:U₀)
      rw [MixedUnionSize.ambient_in_stage G₀ i (x*y),MixedUnionSize.ambient_in_stage G₀ i x,
        MixedUnionSize.ambient_in_stage G₀ i y,←mul_add]
      exact congrArg (fun v : ℝ => τ*v) ((length (ι := ι₀) (k := K∞) (G₀ i)).map_mul x y hx hy)
    · intro i x hx
      exact mul_nonneg (by positivity) ((MixedUnionSize.ambient_in_stage G₀ i x).symm ▸
        (length (ι := ι₀) (k := K∞) (G₀ i)).nonneg _ hx)
    · intro i _ g hg small
      let Z := (V).state i
      let f := oldMap K∞ Z.base.A (Subring.inclusion Z.base.inc t₀)
      have hf : f≠0 := fun eq => parameter_ne p d ℓ b hl hb (congrArg (fun z : G₀ i => (z:U₀)) eq)
      have sm : constantValue (W.geometric (i+1)) K∞ act g<1 := by
        rw [constantValue_eq (W.geometric (i+1)) K∞ act (oldConstants_le («V» := (V)) (i+1)) g
          (final_finite_normal hl hb (V) W.geometric (i+1)).1 (final_finite_normal hl hb (V) W.geometric (i+1)).2]
        change τ*size (ι := ι₀) (k := K∞) (G₀ (i+1)) g < 1
        simpa only [ambient,MixedUnionSize.ambient_in_stage] using small
      apply (W.full_divisor_step hℓ he hbpow hcop htame i).2 f g ℓ hf hg sm (W.selection i).2.2.2.1
      intro P hp
      exact ⟨⟨_,parameter_registered hl hb Z,fun eq => parameter_ne p d ℓ b hl hb (congrArg Subtype.val eq),hp⟩,
        (W.fixed_order i P hp).le⟩
    · intro i h; exact (h trivial).elim

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun
