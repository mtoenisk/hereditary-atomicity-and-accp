import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorRun
import HereditaryAtomicity.PrimeCounterexample.NonnormalEndpointBudget

/-! # Positivity of the actual ratio coordinates on complete rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial CharTwoCounterexample StageUnion InterleavedBlockReturn
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [CharP Ω p]
local notation "k" => ZMod p

variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (S i) i)
    (steps : ∀ i, ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A
local notation "L" => interleavedUnionLength A (completeOrders_integral S H steps)

omit [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p] in
/-- The first endpoint is the literal seed coordinate and has its prescribed
weight for the same arithmetic valuation used by the later rounds. -/
theorem initial_seed_size (initial : (S 0).ArithmeticBoundary) :
    (S 0).rawSize ((H 0).e (Fin.last 0))=8 := by
  rw [show Fin.last 0=0 from rfl,(H 0).seed]
  exact (S 0).seed_size initial

/-- Each new ratio has a genuine positive pole measured by the normalized
length on the union. The finite batch after its creation preserves this length. -/
theorem ratio_nonzero_positive (initial : (S 0).ArithmeticBoundary) (i : ℕ) :
    unionRatio H steps i≠0 ∧ 0<(L).degree (unionRatio H steps i) := by
  let s := steps i
  let : Fintype s.constants := s.finite
  let e := (H i).e (Fin.last i)
  have head : 0<(S i).rawLog e := by
    have v := seven_lt_endpoint H steps (initial_seed_size H initial) i
    change 7 < (S i).scale * ((S i).rawLog e : ℚ) at v
    exact_mod_cast (pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℚ)<7) v) (S i).scale_pos.le)
  have hr : 0<(s.ordinary.arithmeticValuation (s.y:s.ordinary.fields.arithmetic)).log := by
    change 0<(s.ordinary.boundary (Subfield.inclusion s.ordinary.fields.contains (s.y:s.ordinary.fields.arithmetic))).log
    rw [s.ratio_pole _ rfl]
    exact mul_pos (Int.natCast_pos.mpr s.protectedChoice.choice.m_pos) (s.pure.pos_liftRaw e head)
  have ho := (s.arithmeticBoundaries (all_boundaries H steps initial i)).2.1
  constructor
  · intro h
    have hz : (s.y:s.ordinary.fields.arithmetic)=0 := Subtype.ext (congrArg (fun z : D => (z:Ω)) h)
    simp [hz] at hr
  · let : FiniteDimensional (RatFunc k) s.ordinary.fields.arithmetic := s.ordinary.finiteArithmetic
    change 0<completeSize k (((s.y:s.ordinary.fields.arithmetic):Ω))
    rw [completeSize_eq_scale_log s.ordinary.fields.arithmetic s.ordinary.arithmeticValuation ho.norm
      s.ordinary.scale ho.scale (s.y:s.ordinary.fields.arithmetic)]
    exact_mod_cast (mul_pos s.ordinary.scale_pos (show (0:ℚ)<(s.ordinary.arithmeticValuation (s.y:s.ordinary.fields.arithmetic)).log by exact_mod_cast hr))

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun
