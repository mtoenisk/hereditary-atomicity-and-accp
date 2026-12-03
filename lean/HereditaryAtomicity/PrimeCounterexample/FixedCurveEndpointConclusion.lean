import HereditaryAtomicity.PrimeCounterexample.FixedCurve
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointConclusion
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorConstants

/-! # The endpoint and subring conclusions on the fixed-field curve -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample

open Factorization CurveSchedule
open scoped MixedPrimeAlgebra TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {D : Type} [CommRing D] [IsDomain D] [CharP D p]
    [Algebra (ZMod p) D] [Algebra (CurveSeed.Ring p) D] {e y : ℕ → D}

/-- Over the fixed prime field, the same curve and chain satisfy all of the
one-endpoint factorization and non-ACCP subring conclusions in dimension one. -/
theorem FixedFieldCurve.endpointConclusion (H : FixedFieldCurve p D e y) :
    MixedEndpoints.Conclusion p 1 D e := by
  refine ⟨H.hereditarilyAtomic,H.weakACCP,H.weakACCP.isStronglyAtomicDomain,H.strict,
    H.not_accp,by simpa using H.dimension,by simpa using H.trdeg,H.frobeniusReturn,?_⟩
  intro S hS
  obtain ⟨hint,hpure,hspec,hd,ht⟩ := H.subring_invariants S hS
  exact ⟨by simpa using hd,by simpa using ht,hint,hpure,hspec⟩

/-- Normality and integrality persist after every algebraic extension of
the curve's full constant field, including the algebraic closure. -/
theorem FixedFieldCurve.normal_after_constants (H : FixedFieldCurve p D e y) (E : Type*)
    [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] :
    IsDomain (E ⊗[ZMod p] D) ∧ IsIntegrallyClosed (E ⊗[ZMod p] D) := by
  let : IsIntegrallyClosed D := H.normal
  let : FunctionField.IsFullConstantField (ZMod p) (FractionRing D) := H.constants
  exact IdealEndpointDivisorConstants.normalDomain (ZMod p) D (FractionRing D) E
    (fun _ h => FunctionField.IsFullConstantField.mem_range _ _ h)

/-- The prime-field curve after any algebraic extension of its constants. -/
def NormalAfterPrimeFieldExtensions (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [Algebra (ZMod p) R] : Prop :=
  ∀ (E : Type) [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E],
    IsDomain (E ⊗[ZMod p] R) ∧ IsIntegrallyClosed (E ⊗[ZMod p] R)

/-- The dimension-one existence statement keeps the normal curve, both
birational subrings, and the endpoint conclusions on one witness. -/
theorem exists_fixedFieldCurve_with_endpointConclusion (p : ℕ) [Fact p.Prime] :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y ∧ MixedEndpoints.Conclusion p 1 D e ∧
        NormalAfterPrimeFieldExtensions p D ∧
        BirationalWitness.CurveProperties p e ∧ CurveFibreSubring.CurveProperties p e y := by
  obtain ⟨D,e,y,H,B,C⟩ := exists_fixedFieldCurve_with_subrings p
  let : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) D := ZMod.algebra D p
  exact ⟨D,e,y,H,H.endpointConclusion,fun E _ _ _ => H.normal_after_constants E,B,C⟩

end HereditaryAtomicity.PrimeCounterexample
