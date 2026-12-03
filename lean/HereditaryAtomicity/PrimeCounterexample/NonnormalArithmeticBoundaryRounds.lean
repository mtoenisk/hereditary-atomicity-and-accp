import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryBatch
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # Arithmetic boundary induction on each round and its finite firing batch -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

attribute [local instance] ChronologicalRound.finite

open Polynomial IntermediateField
open scoped Polynomial RatFunc IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [CharP Ω p]

variable {S T : PhysicalStage p C Ω}

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- The chosen pure field is the entire root field. -/
theorem FullPureStep.arithmeticBoundary {d : ℕ} (step : FullPureStep S T d)
    (h : S.ArithmeticBoundary) : T.ArithmeticBoundary := by
  exact PhysicalStage.ArithmeticBoundary.pureStep h d step.u step.arithmetic_chosen step.arithmetic
    step.arithmetic_degree step.scale step.ramification

variable {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}

omit [Algebra (ZMod p) C] [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
/-- The stored equality of weighted orders enforces full ramification of
the ordinary successor on every element of the actual old geometric field. -/
theorem ChronologicalRound.ordinary_ramification (s : ChronologicalRound i S T H H')
    (a : s.before.fields.geometric) (b : s.ordinary.fields.geometric) (eq : (a:Ω)=(b:Ω)) :
    s.ordinary.boundary b=(s.before.boundary a)^(s.protectedChoice.choice.m+s.protectedChoice.choice.n) := by
  apply valuation_eq_pow_of_weighted_log s.before.boundary s.ordinary.boundary s.before.scale_pos _
    s.scale _ (s.ordinaryInclusion.size a b eq)
  · have := s.protectedChoice.choice.degree_lt
    omega
  · constructor
    · rintro rfl
      exact Subtype.ext eq.symm
    · rintro rfl
      exact Subtype.ext eq

omit [Algebra (ZMod p) C] in
/-- The full chronological proof retains the boundary before and after
the ordinary step and at the end of the finite batch. -/
theorem ChronologicalRound.arithmeticBoundaries (s : ChronologicalRound i S T H H')
    (h : S.ArithmeticBoundary) : s.before.ArithmeticBoundary ∧ s.ordinary.ArithmeticBoundary ∧ T.ArithmeticBoundary := by
  have hp := s.pure.arithmeticBoundary h
  have ho := PhysicalStage.ArithmeticBoundary.separableStep hp s.ordinaryInclusion.arithmetic
    ((s.y:s.ordinary.fields.arithmetic):Ω) s.arithmetic_field s.arithmetic_separable
    s.arithmetic_degree s.scale s.ordinary_ramification
  exact ⟨hp,ho,s.path.arithmeticBoundary ho⟩

omit [Algebra (ZMod p) C] in
/-- Boundary induction is uniform in the chosen chronological history. -/
theorem arithmeticBoundary_of_rounds (M : ℕ → PhysicalStage p C Ω) (H : ∀ i,PhysicalHistory (M i) i)
    (seed : (M 0).ArithmeticBoundary)
    (steps : ∀ i, Nonempty (ChronologicalRound i (M i) (M (i+1)) (H i) (H (i+1)))) :
    ∀ i,(M i).ArithmeticBoundary := by
  intro i
  induction i with
  | zero => exact seed
  | succ i ih => exact ((steps i).some.arithmeticBoundaries ih).2.2

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
