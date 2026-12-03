import HereditaryAtomicity.PrimeCounterexample.NonnormalBatchRows
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRootField
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalContinuation

/-! # The two marked points of the cover that actually fired -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω κ : Type*} [Field C] [Field Ω] [Field κ] [IsAlgClosed κ]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    {i : ℕ} {r : RawRequest i} {z h : Ω} {cut : ℕ} {S T : PhysicalStage p C Ω}
    (W : ServedAt r z h cut S T)

local notation "K" => S.fields.geometric
local notation "L" => T.fields.geometric
local notation "A" => integralClosure C[X] K
local notation "B" => integralClosure C[X] L

/-- The selected geometric normalization contains the actual unpowered
coordinates. For every old geometric point over the zero fibre it
contains two prolongations, with the opposite coordinate equal to one. -/
theorem ServedAt.geometric_sheets (P : A →+* κ) (vanish : P W.preparation.T=0) :
    ∃ x y : B, ((x : L) : Ω)=W.row.X ∧ ((y : L) : Ω)=W.row.Y ∧
      ∃ α β : B →+* κ, α.comp W.extension.normalMap.toRingHom=P ∧
        β.comp W.extension.normalMap.toRingHom=P ∧ α x=0 ∧ α y=1 ∧ β x=1 ∧ β y=0 := by
  let : FiniteDimensional (RatFunc C) K := S.finiteGeometric
  let : IsFractionRing A K := integralClosure.isFractionRing_of_finite_extension (RatFunc C) K
  have fields : T.fields.geometric.toSubfield=K⟮W.row.X⟯.toSubfield := by
    rw [W.firstCoordinate]
    exact W.geometric
  have degree : Module.finrank K K⟮W.row.X⟯=W.row.m+W.row.n := by
    rw [W.firstCoordinate,W.geometricDegree,W.rowDegree]
  have xy : W.row.X*W.row.Y=((W.preparation.T:K):Ω) :=
    W.row.product.trans (W.endpointParameter.trans (congrArg Subtype.val W.preparation.T_eq))
  have sum : W.row.X^W.row.m+W.row.Y^W.row.n=((W.preparation.H:K):Ω) := by
    rw [W.row.relation,W.residuePeriod,W.blockParameter]
    exact congrArg Subtype.val W.preparation.H_eq
  have ker : RingHom.ker P≠⊥ := (RingHom.ker P).ne_bot_iff.mpr
    ⟨W.preparation.T,vanish,W.preparation.nonzero_T⟩
  have H := (W.preparation.zeros (RingHom.ker P) (RingHom.ker_isPrime P) ker vanish).2
  have hH : P W.preparation.H=1 := by
    change P (W.preparation.H-1)=0 at H
    simpa only [map_sub,map_one,sub_eq_zero] using H
  obtain ⟨X,Y,hx,hy,α,β,fixes,ax,ay,bx,by'⟩ := sheets_of_embedded_root (R := C[X]) K L W.extension.geometric
    W.row.X W.row.Y fields (T.fields.contains W.otherCoordinate) W.preparation.T W.preparation.H
    W.preparation.nonzero_T W.m_pos W.row.n_pos degree xy sum P vanish hH
  exact ⟨X,Y,hx,hy,α,β,
    RingHom.ext (fun b => (fixes b (W.extension.normalMap b) rfl).1),
    RingHom.ext (fun b => (fixes b (W.extension.normalMap b) rfl).2),ax,ay,bx,by'⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
