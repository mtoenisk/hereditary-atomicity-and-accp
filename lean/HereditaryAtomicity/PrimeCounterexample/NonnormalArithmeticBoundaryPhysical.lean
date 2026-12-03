import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryTower
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel

/-! # The arithmetic boundary on the actual subfields of a physical stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial RatFunc IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

/-- The literal restriction of the chosen geometric valuation to the arithmetic field. -/
abbrev PhysicalStage.arithmeticValuation (S : PhysicalStage p C Ω) : Valuation S.fields.arithmetic ℤᵐ⁰ :=
  S.boundary.comap (Subfield.inclusion S.fields.contains)

/-- The normalized value, residue and size refer to one arithmetic field and the same valuation. -/
abbrev PhysicalStage.ArithmeticBoundary (S : PhysicalStage p C Ω) : Prop :=
  EmbeddedArithmeticBoundary S.fields.arithmetic S.arithmeticValuation S.scale

variable {S T : PhysicalStage p C Ω}

/-- The raw order inherits pole data over the prime field from its
actual arithmetic field, including leading-coefficient cancellation. -/
def PhysicalStage.ArithmeticBoundary.rawPoleData [CharP Ω p] (h : S.ArithmeticBoundary) :
    InterleavedBlockReturn.PoleData (ZMod p) S.raw := by
  let := S.fractionRaw
  let := S.finiteRaw
  let := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := S.raw) (A := S.fields.arithmetic) (Subsingleton.elim _ _)
  apply InterleavedBlockReturn.PoleData.ofBoundary S.arithmeticValuation _ fun _ _ hy he => EmbeddedArithmeticBoundary.cancel h hy he
  intro a _
  apply S.nonnegative
  exact (Algebra.IsIntegral.isIntegral (R := (ZMod p)[X]) a).map
    ((IsScalarTower.toAlgHom (ZMod p)[X] S.fields.arithmetic Ω).comp S.raw.val)

/-- On every arithmetic element the selected weight recovers its
normalized pole size in the common overfield. -/
theorem PhysicalStage.ArithmeticBoundary.weighted_log (h : S.ArithmeticBoundary)
    (a : S.fields.arithmetic) (ha : a≠0) :
    S.scale*(S.arithmeticValuation a).log=8*seedPoleSize (k := (ZMod p)) (a:Ω) := by
  have := S.finiteArithmetic
  exact EmbeddedArithmeticBoundary.weighted_log h a ha

/-- The actual union length and the weighted arithmetic pole agree for
each nonzero element present in this stage. -/
theorem PhysicalStage.ArithmeticBoundary.degree_on_order (h : S.ArithmeticBoundary)
    (D : Subalgebra (ZMod p)[X] Ω) [Algebra.IsIntegral (ZMod p)[X] D] (x : D) (a : S.fields.arithmetic)
    (ha : a≠0) (heq : (x:Ω)=(a:Ω)) :
    (seedNormLength D).degree x=((S.scale*(S.arithmeticValuation a).log : ℚ) : ℝ) := by
  change 8*(seedPoleSize (k := (ZMod p)) (x:Ω) : ℝ)=_
  rw [heq]
  exact_mod_cast (h.weighted_log a ha).symm

/-- On a separable physical successor, both arithmetic valuations are
literally the restrictions of the two chosen geometric valuations. -/
theorem PhysicalStage.ArithmeticBoundary.separableStep (h : S.ArithmeticBoundary)
    (inc : S.fields.arithmetic.toSubfield≤T.fields.arithmetic.toSubfield) (u : Ω)
    (field : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield)
    (sep : Algebra.IsSeparable S.fields.arithmetic S.fields.arithmetic⟮u⟯)
    {n : ℕ} (degree : Module.finrank S.fields.arithmetic S.fields.arithmetic⟮u⟯=n)
    (scale : T.scale=S.scale/n)
    (ram : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
      T.boundary b=(S.boundary a)^n) : T.ArithmeticBoundary := by
  have := S.finiteArithmetic
  have := T.finiteArithmetic
  exact EmbeddedArithmeticBoundary.separableStep h S.arithmeticSurjective T.arithmeticSurjective inc
    u field sep degree scale (fun a => ram (Subfield.inclusion S.fields.contains a)
      (Subfield.inclusion T.fields.contains (Subfield.inclusion inc a)) rfl)

/-- A full purely inseparable physical successor inherits the arithmetic
boundary on its chosen carrier and with its actual geometric valuation. -/
theorem PhysicalStage.ArithmeticBoundary.pureStep [CharP Ω p] (h : S.ArithmeticBoundary)
    (d : ℕ) (u : Ω) (field : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield)
    (roots : T.fields.arithmetic.toSubfield=(geometricRootField p S.fields.arithmetic d).toSubfield)
    (degree : Module.finrank S.fields.arithmetic S.fields.arithmetic⟮u⟯=p^d)
    (scale : T.scale=S.scale/(p^d:ℕ))
    (ram : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
      T.boundary b=(S.boundary a)^(p^d)) : T.ArithmeticBoundary := by
  have := S.finiteArithmetic
  have := T.finiteArithmetic
  exact EmbeddedArithmeticBoundary.pureStep h d u field roots degree scale fun a b he =>
    ram (Subfield.inclusion S.fields.contains a) (Subfield.inclusion T.fields.contains b) he

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
