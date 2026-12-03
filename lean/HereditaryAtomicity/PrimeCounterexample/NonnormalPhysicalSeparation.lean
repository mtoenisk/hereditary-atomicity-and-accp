import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory
import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedReturn

/-! # Ordered blocks distinguish points of the completed physical union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial Filter CharTwoCounterexample StageUnion InterleavedBlockReturn
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]
local notation "k" => ZMod p

variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A

/-- Restrict each protected comparison to the actual union. Every member
of the union and every earlier ratio is present in the old raw order
of all sufficiently late comparisons. -/
theorem ordered_blocks_separate {R : ℕ} (b : ℕ → BoundedRatioBlock k R)
    (ordered : BoundedRatioBlock.Ordered b) (f g : D →+* AlgebraicClosure k)
    (agree : ∀ n, f ((b n).value (unionRatio H steps))=g ((b n).value (unionRatio H steps))) : f=g := by
  classical
  let mem (i : ℕ) : (steps i).before.order ≤ D :=
    ((steps i).ordinaryInclusion.raw.trans (steps i).path.extension.raw).trans (le_iSup A (i+1))
  let j (i : ℕ) : (steps i).before.raw →+* D := (algebraMap (steps i).before.raw Ω).codRestrict (D).toSubring
    (fun a => mem i ((steps i).before.rawEquiv a).property)
  let old (i : ℕ) := ((H i).map (steps i).pure.inclusion).e (Fin.last i)
  let z (i : ℕ) := algebraMap k[X] (steps i).before.raw X
  let P (i : ℕ) := Function.Embedding.subtype (· ∈ (steps i).points)
  let K (i : ℕ) := (steps i).constants
  let (i : ℕ) : Fintype (K i) := (steps i).finite
  have data (i : ℕ) : Round p (j i) (z i) (old i) (unionEndpoint H steps (i+1))
      (unionRatio H steps i) (P i) (K i) i := by
    let s := steps i
    let q := s.protectedChoice.codRestrict (D).toSubring
      (fun a => mem i (s.before.rawEquiv a).property)
      ((le_iSup A (i+1)) (s.path.extension.raw (s.ordinary.rawEquiv s.x).property))
      ((unionRatio H steps i).property)
    have ex : (⟨s.ordinary.value s.x,(le_iSup A (i+1)) (s.path.extension.raw (s.ordinary.rawEquiv s.x).property)⟩:D)=
        unionEndpoint H steps (i+1) := Subtype.ext (new_endpoint H steps i)
    exact ex ▸ q
  have range (i : ℕ) (x : D) (hx : (x:Ω)∈(steps i).before.order) : x ∈ (j i).range := by
    obtain ⟨a,ha,eq⟩ := hx
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  apply separate_on_embedded_rounds («D» := D) j z old (unionEndpoint H steps) (unionRatio H steps) data
    (algebraMap k[X] D X) _ _ _ _ b ordered f g agree
  · intro i
    apply Subtype.ext
    change algebraMap (steps i).before.raw Ω (algebraMap k[X] (steps i).before.raw X)=algebraMap k[X] Ω X
    exact (IsScalarTower.algebraMap_apply k[X] (steps i).before.raw Ω X).symm
  · intro x
    obtain ⟨n,hn⟩ := (mem_ring A).mp x.property
    filter_upwards [eventually_ge_atTop n] with i hi
    exact range i x ((steps i).pure.inclusion ((A).monotone hi hn))
  · intro a i hi
    exact range i _ (old_ratio_mem H steps i a hi)
  · intro i
    exact Subtype.ext (PhysicalStage.liftRaw_val _ _)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun
