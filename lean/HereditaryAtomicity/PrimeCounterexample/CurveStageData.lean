import HereditaryAtomicity.PrimeCounterexample.CurveStageField
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # The geometric invariants carried between ordinary and balanced steps -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation CharTwoCounterexample
open scoped WithZero

variable (p : ℕ) [Fact p.Prime] (S : Stage (CurveSeed.Ring p) (CommonField p) p)
local instance : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance : Algebra (ZMod p) S.ring := ZMod.algebra _ _
local instance : FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

/-- The field, the point at infinity and the affine endpoint data belong to
the actual subalgebra of the fixed common separable closure. -/
structure StageData where
  smooth : Algebra.Smooth (ZMod p) S.ring
  infinity : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)
  positive : 0 < (infinity.point.valuation (FractionRing S.ring)
    (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log
  radical : (Ideal.span {S.endpoint}).IsRadical
  zero : S.ring →ₐ[ZMod p] AlgebraicClosure (ZMod p)
  vanishes : zero S.endpoint = 0
  noncritical : ¬ CriticalAt zero S.endpoint

/-- The integer pole order on the actual realized stage. -/
def StageData.pole {p : ℕ} [Fact p.Prime] {S : Stage (CurveSeed.Ring p) (CommonField p) p}
    (H : StageData p S) (a : S.ring) : ℤ :=
  (H.infinity.point.valuation (FractionRing S.ring) (algebraMap S.ring _ a)).log

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
