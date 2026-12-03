import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # The arithmetic pole of a raw element under a physical pure extension -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [CharP Ω p]
    {S T : PhysicalStage p C Ω} {d : ℕ}

theorem FullPureStep.log_liftRaw (s : FullPureStep S T d) (a : S.raw) :
    T.rawLog (PhysicalStage.liftRaw s.inclusion a)=(p^d:ℕ)*S.rawLog a := by
  change (T.boundary (Subfield.inclusion T.fields.contains _)).log=_
  rw [s.ramification (Subfield.inclusion S.fields.contains (a:S.fields.arithmetic))
    (Subfield.inclusion T.fields.contains (PhysicalStage.liftRaw s.inclusion a:T.fields.arithmetic)) (PhysicalStage.liftRaw_val s.inclusion a).symm,WithZero.log_pow,Int.nsmul_eq_mul]
  rfl

theorem FullPureStep.pos_liftRaw (s : FullPureStep S T d) (a : S.raw) (hp : 0<S.rawLog a) :
    0<T.rawLog (PhysicalStage.liftRaw s.inclusion a) := by
  rw [s.log_liftRaw]
  exact mul_pos (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos d) hp

omit [CharP Ω p] in
theorem BatchExtension.pos_liftRaw (s : BatchExtension S T) (a : S.raw) (hp : 0<S.rawLog a) :
    0<T.rawLog (PhysicalStage.liftRaw s.raw a) := by
  have h := (s.scaled_rawLog a).trans_gt (mul_pos S.scale_pos (show (0:ℚ)<S.rawLog a by exact_mod_cast hp))
  exact_mod_cast (pos_of_mul_pos_right h T.scale_pos.le)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
