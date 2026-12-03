import HereditaryAtomicity.PrimeCounterexample.CurveUnionLength

/-! # The lattice spacing and integer pole units of an embedded curve stage -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample
open scoped WithZero

variable {p : ℕ} [Fact p.Prime]

local instance finiteStageField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

private theorem positive_finrank (k L : Type*) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] : 0 < Module.finrank k L :=
  Module.finrank_pos

/-- The absolute function-field degree of each finite stage is positive. -/
theorem Stage.absolute_degree_pos (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    Nat.lt 0 (Module.finrank (RatFunc (ZMod p)) (FractionRing S.ring)) :=
  positive_finrank (RatFunc (ZMod p)) (FractionRing S.ring)

/-- The pole of a nonzero affine function in the upper stage, in its own
DVR units, is its normalized size times the upper absolute degree over eight. -/
theorem Stage.log_eq_scale_poleLength (T : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing T.ring)) (g : T.ring) (hg : g ≠ 0) :
    (((P.point.valuation _ (algebraMap T.ring (FractionRing T.ring) g)).log : ℤ) : ℝ) =
      T.poleLength.degree g * ((Module.finrank (RatFunc (ZMod p)) (FractionRing T.ring) : ℝ) / 8) := by
  have hd := (Nat.cast_pos (α := ℝ)).mpr T.absolute_degree_pos
  rw [T.poleLength_eq_log P g hg]
  field_simp

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
