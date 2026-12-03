import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorRun
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorSheet
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalTowerSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturnRatios
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalGeometry

/-! # Small blocks from the registered ordinary scalar test on the physical run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]
local notation "k" => ZMod p

variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))

/-- Choose a birth stage for the dividend. Its endpoint has positive pole,
so a maximal ideal in the actual arithmetic normalization supplies the
positive old order for every subsequent terminal sheet. -/
theorem PhysicalRun.dividend_orders (seed : (S 0).rawSize ((H 0).e (Fin.last 0))=8)
    (f : ring (completeOrders S H steps)) (hf : f≠0) :
    ∃ c seed ord : ℕ, 0<seed ∧ ∀ i ≥ c, ∃ F : IntermediateField k Ω,
      NormalizedPairOrders F (PhysicalRun.ratio H steps i) f seed ord := by
  classical
  obtain ⟨t,ht⟩ := (mem_ring (completeOrders S H steps)).mp f.property
  obtain ⟨a,ha,eq⟩ := ht
  let K := (S t).fields.arithmetic
  let B := integralClosure k[X] K
  let : Module.Finite k[X] (S t).raw := (S t).finiteRaw
  let : IsScalarTower k k[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsDedekindDomain B := (physical_normalization_geometry (S t)).2.2.2
  let j : (S t).raw →ₐ[k[X]] B := Subalgebra.inclusion (fun b hb =>
    (Algebra.IsIntegral.isIntegral (R := k[X]) (⟨b,hb⟩:(S t).raw)).map (S t).raw.val)
  let z := j ((H t).e (Fin.last t))
  let old := j ⟨a,ha⟩
  have pos : 0<((S t).arithmeticValuation (z:K)).log := by
    have h := PhysicalRun.seven_lt_endpoint H steps seed t
    change 7 < (S t).scale * (((S t).arithmeticValuation (z:K)).log:ℚ) at h
    exact_mod_cast (pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℚ)<7) h) (S t).scale_pos.le)
  have nz : z≠0 := fun h => by simp [h] at pos
  have nonunit : ¬IsUnit z := not_isUnit_of_endpoint_pole B.val.toRingHom (S t).arithmeticValuation
    (fun b => (S t).nonnegative (Subfield.inclusion (S t).fields.contains (b:K))
      (b.property.map (IsScalarTower.toAlgHom k[X] K Ω))) z pos
  have onz : old≠0 := fun h => hf (Subtype.ext ((show ((old:K):Ω)=(f:Ω) from eq).symm.trans
    (congrArg (fun b : B => ((b:K):Ω)) h)))
  let D := (ring (completeOrders S H steps)).toSubring
  have late := PhysicalRun.terminalSheets H steps ({f}:Finset D) t z rfl nz (fun _ => old)
    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact eq) (fun _ _ => onz)
    f (Finset.mem_singleton_self f)
  exact eventual_orders_of_endpoint_sheets (PhysicalRun.sheetFields H steps) (PhysicalRun.ratio H steps)
    f z old nz nonunit late

/-- On the actual scheduled tower, the registered scalar computation on
the signed chart suffices for uniform small-block divisors. -/
theorem PhysicalRun.small_blocks_of_registered_scalar (initial : (S 0).ArithmeticBoundary)
    (f : ring (completeOrders S H steps)) (hf : f≠0)
    (signed : ∃ c, ∀ j ≥ c, ∀ fj : (S j).order, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio) :
    HasSmallBlockDivisors (interleavedUnionLength (completeOrders S H steps) (completeOrders_integral S H steps)) k
      (fun i => inclusion (completeOrders S H steps) (i+1) (steps i).outputRatio) f :=
  small_blocks_on_chronological_union S H steps initial f hf signed
    (PhysicalRun.dividend_orders H steps (PhysicalRun.initial_seed_size H initial) f hf)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
