import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPhysical
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorBoundary

/-! # The measured place and moving parameter on the chosen simple extension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField RatFunc WithZero
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

variable {S T : PhysicalStage p C Ω} (inc : S.fields.arithmetic.toSubfield≤T.fields.arithmetic.toSubfield)
    (u : Ω) (field : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield)
local notation "k" => ZMod p
local notation "A" => S.fields.arithmetic
local notation "B" => T.fields.arithmetic
local notation "E" => S.fields.arithmetic⟮u⟯

/-- Use the literal selected valuation on the isomorphic simple extension. -/
def simpleBoundary : Valuation E ℤᵐ⁰ := by
  let := (Subfield.inclusion inc).toAlgebra
  exact T.arithmeticValuation.comap (arithmeticAdjoinEquiv inc u field).symm.toRingHom

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
theorem simpleBoundary_value (a : E) (b : B) (eq : (a:Ω)=(b:Ω)) :
    simpleBoundary inc u field a=T.arithmeticValuation b := by
  let := (Subfield.inclusion inc).toAlgebra
  exact congrArg T.arithmeticValuation (Subtype.ext eq)

theorem simpleBoundary_size (h : T.ArithmeticBoundary) (a : E) :
    completeSize k (a:Ω)=((T.scale*(simpleBoundary inc u field a).log:ℚ):ℝ) := by
  let := (Subfield.inclusion inc).toAlgebra
  let b := (arithmeticAdjoinEquiv inc u field).symm a
  have := T.finiteArithmetic
  exact completeSize_eq_scale_log B T.arithmeticValuation h.norm T.scale h.scale b

attribute [local instance 2000] Algebra.toSMul

theorem simpleBoundary_chart (start : S.HasMovingChart) (sep : Algebra.IsSeparable A E)
    {n : ℕ} (deg : Module.finrank A E=n)
    (ram : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
      T.boundary b=(S.boundary a)^n) :
    ∃ (c : MovingPoleChart («k» := k) A) (d : MovingPoleChart («k» := k) E),
      c.valuation=S.arithmeticValuation ∧ d.valuation=simpleBoundary inc u field ∧
      d.coordinate=algebraMap A E c.coordinate ∧ ∃ N : ℕ, 0<N ∧ (c.coordinate:Ω)^N=algebraMap k[X] Ω X := by
  let := (Subfield.inclusion inc).toAlgebra
  have : IsScalarTower (RatFunc k) A B := .of_algebraMap_eq fun _ => rfl
  have := T.finiteArithmetic
  have : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  let eq := arithmeticAdjoinEquiv inc u field
  have : FiniteDimensional A E := Module.Finite.of_surjective eq.toLinearMap eq.surjective
  have : IsScalarTower k A E := .of_algebraMap_eq' (Subsingleton.elim _ _)
  change ∃ c : MovingPoleChart («k» := k) A, c.valuation=S.arithmeticValuation ∧
    ∃ N : ℕ, 0<N ∧ (c.coordinate:Ω)^N=algebraMap k[X] Ω X at start
  obtain ⟨c,val,N,hN,hpow⟩ := start
  have sur : Function.Surjective (simpleBoundary inc u field) := T.arithmeticSurjective.comp eq.symm.surjective
  have scale (a : A) : simpleBoundary inc u field (algebraMap A E a)=(c.valuation a)^Module.finrank A E := by
    rw [val,deg]
    exact ram (Subfield.inclusion S.fields.contains a)
      (Subfield.inclusion T.fields.contains (Subfield.inclusion inc a)) rfl
  obtain ⟨d,coord,v⟩ := c.separable_extension _ sur scale
  exact ⟨c,d,val,v,coord,N,hN,hpow⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
