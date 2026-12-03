import HereditaryAtomicity.PrimeCounterexample.NonnormalBatchHistory

/-! # Finite endpoint histories in actual affine orders -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
variable {S T : PhysicalStage p C Ω}

/-- Each element of the actual image has a unique representative in the stage order. -/
noncomputable def PhysicalStage.rawEquiv (S : PhysicalStage p C Ω) : S.raw ≃ₐ[(ZMod p)[X]] S.order :=
  Subalgebra.equivMapOfInjective S.raw (IsScalarTower.toAlgHom (ZMod p)[X] S.fields.arithmetic Ω) Subtype.val_injective

noncomputable def PhysicalStage.liftRaw (j : S.order ≤ T.order) : S.raw →ₐ[(ZMod p)[X]] T.raw :=
  T.rawEquiv.symm.toAlgHom.comp ((Subalgebra.inclusion j).comp S.rawEquiv.toAlgHom)

theorem PhysicalStage.liftRaw_val (j : S.order ≤ T.order) (a : S.raw) :
    (((PhysicalStage.liftRaw j a):T.fields.arithmetic):Ω)=((a:S.fields.arithmetic):Ω) :=
  congrArg Subtype.val (T.rawEquiv.apply_symm_apply (Subalgebra.inclusion j (S.rawEquiv a)))

/-- At ordinary index i the first i ratios and all i+1 endpoints are
actual elements of the current raw affine order. -/
structure PhysicalHistory (S : PhysicalStage p C Ω) (i : ℕ) where
  e : Fin (i+1) → S.raw
  y : Fin i → S.raw
  seed : e 0=algebraMap (ZMod p)[X] S.raw X
  product : ∀ j : Fin i, e j.castSucc=e j.succ*y j

noncomputable def PhysicalHistory.start (S : PhysicalStage p C Ω) : PhysicalHistory S 0 :=
  ⟨fun _ => algebraMap (ZMod p)[X] S.raw X,Fin.elim0,rfl,fun j => Fin.elim0 j⟩

variable {i : ℕ}

/-- Both a pure extension and each inserted separable cover transport the
history by its literal ambient inclusion. -/
noncomputable def PhysicalHistory.map (H : PhysicalHistory S i) (j : S.order≤T.order) : PhysicalHistory T i where
  e a := PhysicalStage.liftRaw j (H.e a)
  y a := PhysicalStage.liftRaw j (H.y a)
  seed := by rw [H.seed,AlgHom.commutes]
  product a := by rw [H.product a,map_mul]

/-- Append the new ordinary endpoint and ratio on their exact signed equation. -/
noncomputable def PhysicalHistory.append (H : PhysicalHistory S i) (x y : S.raw)
    (eq : H.e (Fin.last i)=x*y) : PhysicalHistory S (i+1) where
  e := Fin.snoc H.e x
  y := Fin.snoc H.y y
  seed := by
    change Fin.snoc (α := fun _ : Fin (i+2) => S.raw) H.e x (Fin.castSucc (0 : Fin (i+1)))=_
    rw [Fin.snoc_castSucc,H.seed]
  product j := by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,Fin.snoc_last,eq]
    | cast j =>
      rw [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_castSucc,H.product j]

/-- The schedule uses the historical endpoint at the requested old
index, and the complete current ratio block including its terminal factor. -/
def PhysicalHistory.requestEndpoint (H : PhysicalHistory S (i+1)) (r : RawRequest i) : S.raw :=
  H.e ⟨r.old,by have := r.1.isLt; exact lt_trans this (by omega)⟩

noncomputable def PhysicalHistory.requestBlock (H : PhysicalHistory S (i+1)) (r : RawRequest i) : S.raw :=
  r.block (fun j => if hj : j < i+1 then H.y ⟨j,hj⟩ else 1)

/-- Pole measured in the unscaled discrete value group of the stage. -/
noncomputable def PhysicalStage.rawLog (S : PhysicalStage p C Ω) (a : S.raw) : ℤ :=
  (S.boundary (Subfield.inclusion S.fields.contains (a:S.fields.arithmetic))).log

theorem BatchExtension.scaled_rawLog {S T : PhysicalStage p C Ω} (ext : BatchExtension S T) (a : S.raw) :
    T.scale*T.rawLog (PhysicalStage.liftRaw ext.raw a)=S.scale*S.rawLog a :=
  ext.size _ _ (PhysicalStage.liftRaw_val _ _).symm

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
