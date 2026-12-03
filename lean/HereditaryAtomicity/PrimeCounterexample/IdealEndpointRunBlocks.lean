import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunCutoff
import HereditaryAtomicity.PrimeCounterexample.MixedUnionCutoffs

/-! # Bounded blocks on the native marked union, with its actual scale -/

noncomputable section
set_option maxHeartbeats 1200000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedPoints MixedDivisorDegree MixedPrincipalSize CharTwoCounterexample
open StageUnion SmallDivisorDescent
attribute [local instance] FractionRing.liftAlgebra

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (MixedAdaptiveTower.ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)
local notation "k∞" => FinalConstants p V.C
local instance runBlocksInstance1 : Algebra k∞ U := (V.unionRing.subtype.comp V.scalar).toAlgebra
variable {ι : Type*} [Algebra (Seed ι (FinalConstants p V.C)) U]
variable (h₀ : ∀ z : Seed ι (FinalConstants p V.C), algebraMap _ U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U))
local notation "G" => V.finalModels h₀
local notation "cτ" => ((ℓ : ℝ)/16)
variable [∀ i, IsIntegrallyClosed (V.finalModels h₀ i)] [∀ i, Module.Finite (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]
    [∀ i, FaithfulSMul (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]
variable [∀ i, Algebra (FinalConstants p V.C) (V.finalModels h₀ i)] [∀ i, IsScalarTower (FinalConstants p V.C) (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]
  [Algebra (FinalConstants p V.C) (CharTwoCounterexample.StageUnion.ring (V.finalModels h₀))] [IsScalarTower (FinalConstants p V.C) (Seed ι (FinalConstants p V.C)) (CharTwoCounterexample.StageUnion.ring (V.finalModels h₀))]
  [ambientTower : @IsScalarTower (FinalConstants p V.C) (CharTwoCounterexample.StageUnion.ring (V.finalModels h₀)) U
    (inferInstance : Algebra (FinalConstants p V.C) (CharTwoCounterexample.StageUnion.ring (V.finalModels h₀))).toSMul
    (inferInstance : Algebra (CharTwoCounterexample.StageUnion.ring (V.finalModels h₀)) U).toSMul
    (inferInstance : Algebra (FinalConstants p V.C) U).toSMul]
include ambientTower

/-- A small-divisor cutoff is used on the same union in which the ratios were
selected. The spacing at its initial stage is ℓ/16 times the normalized
degree quantum. At size zero the coefficient belongs to the final constants. -/
theorem marked_blocks_of_cutoff {i R : ℕ}
    (constant : ∀ a : G i, a≠0 → size (ι := ι) (k := k∞) (G i) a=0 → a ∈ (algebraMap k∞ (G i)).range)
    (f : G i) (hf : f≠0)
    (steps : InterleavedDivisorSteps (afterCutoff G i) f (fun _ => True)
      (fun n => V.finalRatio h₀ (i+n)) (fun z => cτ*MixedUnionSize.ambient G z) R) :
    HasSmallBlockDivisors (V.markedLength h₀) k∞ V.ratio (V.finalModelsEquiv h₀ (inclusion G i f)) := by
  let e := V.finalModelsEquiv h₀
  let L := V.markedLength h₀
  let len := MixedUnionSize.length G
  have hc : 0 < cτ := by positivity
  let δ := cτ * MixedUnionSize.quantum G i
  have hδ : 0 < δ := mul_pos hc (MixedUnionSize.quantum_pos G i)
  refine ⟨R,min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro y hd _ hsmall
  have hd' := map_dvd e.symm.toRingHom hd
  change e.symm y ∣ e.symm (e _) at hd'
  rw [e.symm_apply_apply] at hd'
  have hy : cτ*MixedUnionSize.ambient G (y : U) = L.degree y := by
    change cτ*MixedUnionSize.ambient G ((e.symm y : CharTwoCounterexample.StageUnion.ring G) : U) = _
    rw [MixedUnionSize.ambient_in_union]
    rfl
  obtain ⟨b,I,a,hb,hsize,hs,_,hprod⟩ := DivisorCutoff.small_divisor_form_after_cutoff G i f hf
    (fun _ => True) (V.finalRatio h₀) (fun z => cτ*MixedUnionSize.ambient G z) R steps (e.symm y) hd'
    (hy.trans_lt (lt_min_iff.mp hsmall).1)
  have hn := ne_zero_of_dvd_ne_zero hf hb
  have hiIncl : Function.Injective (inclusion G i) := fun _ _ h => Subtype.ext (congrArg (fun x : CharTwoCounterexample.StageUnion.ring G => (x : U)) h)
  obtain ⟨j,hj⟩ := MixedUnionSize.stage_lattice G i b
  have hz : len.degree (inclusion G i b) = 0 := by
    apply le_antisymm _ (len.nonneg _ ((map_ne_zero_iff _ hiIncl).mpr hn))
    by_contra! hpos
    have hjpos : 0 < j := by
      have hjr := (mul_pos_iff_of_pos_left (MixedUnionSize.quantum_pos G i)).mp (hj ▸ hpos)
      exact_mod_cast hjr
    have lj : (1 : ℝ) ≤ j := by exact_mod_cast (show (1:ℤ) ≤ j by omega)
    have hlow : δ ≤ cτ*len.degree (inclusion G i b) := by
      rw [hj,←mul_assoc]
      exact le_mul_of_one_le_right hδ.le lj
    have hi : cτ*len.degree (inclusion G i b) ≤ L.degree y := by
      rw [←hy]
      change cτ*(MixedUnionSize.length G).degree (inclusion G i b) ≤ _
      rw [MixedUnionSize.length_inclusion]
      have heval : (e.symm y : U) = (y : U) := rfl
      simpa only [MixedUnionSize.ambient_in_stage,heval] using hsize
    exact (lt_min_iff.mp hsmall).2.not_ge (hlow.trans hi)
  obtain ⟨c,hc₀⟩ := constant b hn ((MixedUnionSize.length_inclusion G i b).symm.trans hz)
  have he : inclusion G i b = algebraMap k∞ (CharTwoCounterexample.StageUnion.ring G) c := hc₀ ▸ ((inclusion G i).restrictScalars k∞).commutes c
  have hne : c ≠ 0 := by
    rintro rfl
    apply hn
    apply hiIncl
    simpa only [map_zero] using he
  refine ⟨I,a,c,hne,Subtype.ext ?_,fun j hj => (hs j hj).2.2⟩
  have hbc : (b : U) = algebraMap k∞ U c :=
    (congrArg (fun x : CharTwoCounterexample.StageUnion.ring G => (x : U)) he).trans (IsScalarTower.algebraMap_apply k∞ (CharTwoCounterexample.StageUnion.ring G) U c).symm
  change (y : U) = V.unionRing.subtype (V.scalar c * ∏ j ∈ I, V.ratio j ^ a j)
  rw [map_mul,map_prod]
  simp only [map_pow]
  change (y : U) = algebraMap k∞ U c * ∏ j ∈ I, (V.ratio j : U) ^ a j
  rw [←hbc]
  exact hprod

/-- The cutoff dividend can occur at any stage. Each dividend has its own
eventual exponent bound and positive block threshold. -/
theorem marked_blocks_of_tails
    (constant : ∀ i (a : G i), a≠0 → size (ι := ι) (k := k∞) (G i) a=0 → a ∈ (algebraMap k∞ (G i)).range)
    (tails : ∀ j (w : G j), w≠0 → ∃ i ≥ j, ∃ R : ℕ, ∃ f : G i, inclusion G i f = inclusion G j w ∧
      InterleavedDivisorSteps (afterCutoff G i) f (fun _ => True) (fun n => V.finalRatio h₀ (i+n))
        (fun z => cτ*MixedUnionSize.ambient G z) R)
    (w : V.unionRing) (hw : w ≠ 0) : HasSmallBlockDivisors (V.markedLength h₀) k∞ V.ratio w := by
  let e := V.finalModelsEquiv h₀
  let v := e.symm w
  obtain ⟨j,hj⟩ := (mem_ring G).mp v.property
  let z : G j := ⟨v,hj⟩
  have hn : z ≠ 0 := fun h => hw (by
    rw [←e.apply_symm_apply w]; exact (congrArg (fun x : G j => e (inclusion G j x)) h).trans (by simp))
  obtain ⟨i,_,R,f,he,steps⟩ := tails j z hn
  have hjIncl : Function.Injective (inclusion G j) := fun _ _ eq => Subtype.ext (congrArg (fun x : CharTwoCounterexample.StageUnion.ring G => (x : U)) eq)
  have hf : f ≠ 0 := fun h => hn (hjIncl (by simpa [h] using he.symm))
  have eq : e (inclusion G i f) = w := (congrArg e he).trans (e.apply_symm_apply _)
  exact eq ▸ V.marked_blocks_of_cutoff h₀ (constant i) f hf steps

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
