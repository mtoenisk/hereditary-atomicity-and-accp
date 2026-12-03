import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The identity equivalence with a chosen simple extension in a fixed ambient field -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IntermediateField
open scoped IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}

/-- Identify an actual intermediate field with the simple extension on the
same underlying subfield, keeping the literal inclusion of every old element. -/
noncomputable def arithmeticAdjoinEquiv (inc : A.toSubfield≤B.toSubfield) (u : Ω) (_field : B.toSubfield=A⟮u⟯.toSubfield) :
    letI := (Subfield.inclusion inc).toAlgebra
    B ≃ₐ[A] A⟮u⟯ := by
  letI := (Subfield.inclusion inc).toAlgebra
  exact { toFun := fun a => ⟨(a:Ω),_field.le a.property⟩
          invFun := fun a => ⟨(a:Ω),_field.ge a.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }

@[simp] theorem arithmeticAdjoinEquiv_val (inc : A.toSubfield≤B.toSubfield) (u : Ω)
    (field : B.toSubfield=A⟮u⟯.toSubfield) (b : B) :
    ((arithmeticAdjoinEquiv inc u field b : A⟮u⟯) : Ω)=(b:Ω) := rfl

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
