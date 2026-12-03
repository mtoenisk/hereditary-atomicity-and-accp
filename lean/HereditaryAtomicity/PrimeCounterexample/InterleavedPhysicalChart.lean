import HereditaryAtomicity.PrimeCounterexample.InterleavedEmbeddedChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryAdjoin
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel

/-! # Moving separating coordinates on the arithmetic fields of the physical schedule -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

local notation "k" => ZMod p

/-- A separating parameter in the actual arithmetic field, whose power
is the original seed and whose place induces the physical valuation. -/
abbrev PhysicalStage.HasMovingChart (S : PhysicalStage p C Ω) : Prop :=
  EmbeddedMovingChart (S.fields.arithmetic.restrictScalars k)
    (S.boundary.comap (Subfield.inclusion S.fields.contains)) (algebraMap k[X] Ω X)

variable {S T : PhysicalStage p C Ω}

theorem PhysicalStage.HasMovingChart.separable (h : S.HasMovingChart)
    (inc : S.fields.arithmetic.toSubfield≤T.fields.arithmetic.toSubfield) (u : Ω)
    (field : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield)
    (sep : Algebra.IsSeparable S.fields.arithmetic S.fields.arithmetic⟮u⟯)
    {n : ℕ} (degree : Module.finrank S.fields.arithmetic S.fields.arithmetic⟮u⟯=n)
    (ram : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
      T.boundary b=(S.boundary a)^n) : T.HasMovingChart := by
  let A := S.fields.arithmetic
  let B := T.fields.arithmetic
  let := (Subfield.inclusion inc).toAlgebra
  have : IsScalarTower (RatFunc k) A B := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) B := T.finiteArithmetic
  have : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  let e := arithmeticAdjoinEquiv inc u field
  have : Algebra.IsSeparable A B := .of_algHom A A⟮u⟯ e.toAlgHom
  have deg := e.toLinearEquiv.finrank_eq.trans degree
  apply h.separableStep (G := B.restrictScalars k) inc T.arithmeticSurjective (show FiniteDimensional A B from inferInstance)
    (show Algebra.IsSeparable A B from inferInstance)
  intro a
  change T.boundary _ = (S.boundary _)^(Module.finrank A B)
  rw [deg]
  exact ram _ _ rfl

theorem PhysicalStage.HasMovingChart.pure [CharP Ω p] [PerfectRing Ω p] (h : S.HasMovingChart)
    (d : ℕ) (field : T.fields.arithmetic.toSubfield=(geometricRootField p S.fields.arithmetic d).toSubfield)
    (ram : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
      T.boundary b=(S.boundary a)^(p^d)) : T.HasMovingChart := by
  apply h.pureStep (G := T.fields.arithmetic.restrictScalars k) p d (fun c => ZMod.pow_card_pow c)
  · ext x
    change x ∈ T.fields.arithmetic.toSubfield ↔ x^(p^d) ∈ S.fields.arithmetic
    rw [field]
    rfl
  · intro a b eq
    exact ram (Subfield.inclusion S.fields.contains a) (Subfield.inclusion T.fields.contains b) eq

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
