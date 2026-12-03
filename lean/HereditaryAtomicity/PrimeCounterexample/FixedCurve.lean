import HereditaryAtomicity.PrimeCounterexample.CurveFixedExamples
import HereditaryAtomicity.PrimeCounterexample.HayesHsuTheorem

/-! # A hereditarily atomic curve over every prime field -/

namespace HereditaryAtomicity.PrimeCounterexample

open CurveSchedule

/-- Over each prescribed prime field there is one normal hereditarily atomic
weak-ACCP curve with a strict chain, together with two birational subrings.
The Frobenius subring has the stated bad pair. The first-endpoint fibre
subring is hereditarily ACCP and omits all Frobenius powers of the first ratio. -/
theorem exists_fixedFieldCurve_with_subrings (p : ℕ) [Fact p.Prime] :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y ∧ BirationalWitness.CurveProperties p e ∧
        CurveFibreSubring.CurveProperties p e y :=
  exists_fixedFieldCurve_with_subrings_of_hsu p fun k _ _ _ => hsuCoefficientEstimate k

/-- The same construction gives the fixed-field curve, its strict endpoint
chain, and elementwise Frobenius return in every non-ACCP subring. -/
theorem exists_fixedFieldCurve (p : ℕ) [Fact p.Prime] :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y :=
  exists_fixedFieldCurve_of_hsu p fun k _ _ _ => hsuCoefficientEstimate k

end HereditaryAtomicity.PrimeCounterexample
