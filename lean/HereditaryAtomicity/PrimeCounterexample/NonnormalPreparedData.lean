import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel

/-! # The chosen geometric and arithmetic data at a firing request -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- Composition carries a prepared root through every preceding firing
without changing its scaled pole. -/
theorem BatchExtension.trans {S T U : PhysicalStage p C Ω} (f : BatchExtension S T) (g : BatchExtension T U) :
    BatchExtension S U where
  arithmetic := f.arithmetic.trans g.arithmetic
  geometric := f.geometric.trans g.geometric
  raw := f.raw.trans g.raw
  separable := by
    let := (Subfield.inclusion f.geometric).toAlgebra
    let := (Subfield.inclusion g.geometric).toAlgebra
    let := (Subfield.inclusion (f.geometric.trans g.geometric)).toAlgebra
    let : IsScalarTower S.fields.geometric T.fields.geometric U.fields.geometric :=
      .of_algebraMap_eq fun _ => rfl
    let : Algebra.IsSeparable S.fields.geometric T.fields.geometric := f.separable
    let : Algebra.IsSeparable T.fields.geometric U.fields.geometric := g.separable
    exact Algebra.IsSeparable.trans S.fields.geometric T.fields.geometric U.fields.geometric
  size := by
    intro a c hac
    let b := Subfield.inclusion f.geometric a
    exact (g.size b c hac).trans (f.size a b rfl)

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
theorem BatchExtension.refl (S : PhysicalStage p C Ω) : BatchExtension S S where
  arithmetic := le_rfl
  geometric := le_rfl
  raw := le_rfl
  separable := by
    let := (Subfield.inclusion (le_refl S.fields.geometric.toSubfield)).toAlgebra
    exact ⟨fun x => (isSeparable_algebraMap (F := S.fields.geometric) (K := S.fields.geometric) x)⟩
  size := fun a b h => by rw [show a=b from Subtype.ext h]

variable {S T : PhysicalStage p C Ω}

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- The arithmetic order elements at a firing can be read in the later
raw ring from its literal inclusion in the ambient closure. -/
theorem BatchExtension.raw_mem (f : BatchExtension S T) (a : S.raw) :
    Subfield.inclusion f.arithmetic (a:S.fields.arithmetic) ∈ T.raw := by
  obtain ⟨b,hb,h⟩ := f.raw (show ((a:S.fields.arithmetic):Ω) ∈ S.order from ⟨_,a.property,rfl⟩)
  exact (show b=Subfield.inclusion f.arithmetic a from Subtype.ext h) ▸ hb

/-- The integral closure over the geometric polynomial seed is
functorial for the actual inclusion of the two embedded fields. -/
noncomputable def BatchExtension.normalMap (f : BatchExtension S T) :
    integralClosure C[X] S.fields.geometric →ₐ[C[X]] integralClosure C[X] T.fields.geometric :=
  let j := (IntermediateField.inclusion (show S.fields.geometric≤T.fields.geometric from f.geometric)).restrictScalars C[X]
  (j.comp (integralClosure C[X] S.fields.geometric).val).codRestrict _
    (fun a => a.property.map j)

/-- The affine equations of a translated cover are prepared immediately
after the ordinary step. All elements belong to actual stage rings or
fields and the exceptional zero condition is a test on its normalization. -/
structure PreparedFiring (S : PhysicalStage p C Ω) {i : ℕ} (r : RawRequest i) where
  endpoint : S.raw
  block : S.raw
  endpoint_ne : endpoint≠0
  t : S.fields.arithmetic
  g : S.fields.arithmetic
  s : ℕ
  s_pos : 0<s
  endpoint_power : t^r.rootPower p=(endpoint:S.fields.arithmetic)^r.power
  block_power : g^r.rootPower p=(block:S.fields.arithmetic)
  separating : ¬∃ a : S.fields.geometric,a^p=Subfield.inclusion S.fields.contains g
  T : integralClosure C[X] S.fields.geometric
  H : integralClosure C[X] S.fields.geometric
  z : integralClosure C[X] S.fields.geometric
  nonzero_T : T≠0
  nonzero_z : z≠0
  T_eq : Subfield.inclusion S.fields.contains t=(T:S.fields.geometric)
  H_eq : Subfield.inclusion S.fields.contains (1+g^(p^s)-g)=(H:S.fields.geometric)
  zeros : ∀ Q : Ideal (integralClosure C[X] S.fields.geometric),Q.IsPrime → Q≠⊥ →
    T ∈ Q → z ∈ Q ∧ H-1 ∈ Q
  fires : 6<S.scale*(S.boundary T).log

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
