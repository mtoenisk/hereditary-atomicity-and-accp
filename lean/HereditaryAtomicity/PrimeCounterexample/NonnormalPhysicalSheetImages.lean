import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalFiringSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalStagePoints

/-! # The two specializations on the literal arithmetic normalization -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω κ : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [Field κ] [IsAlgClosed κ]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
attribute [local instance] Polynomial.algebra
variable (S : PhysicalStage p C Ω)
local notation "AS" => PhysicalNormalImage S.fields.arithmetic
local notation "GS" => PhysicalNormalImage S.fields.geometric

variable {S} {T : PhysicalStage p C Ω} {i cut : ℕ} {r : RawRequest i} {z h : Ω}
    (W : ServedAt r z h cut S T)
local notation "AT" => PhysicalNormalImage T.fields.arithmetic
local notation "GT" => PhysicalNormalImage T.fields.geometric

omit [Algebra (ZMod p) C] in
include W in
theorem ServedAt.arithmeticNormal_le : (AS).toSubring ≤ (AT).toSubring := fun _ hw =>
  (mem_physicalNormal _).mpr ⟨W.extension.arithmetic ((mem_physicalNormal _).mp hw).1,
    ((mem_physicalNormal _).mp hw).2⟩

omit [Algebra (ZMod p) C] in
/-- The unpowered coordinates belong to the chosen finite arithmetic
normalization although only their powers are stipulated in the raw ring. -/
theorem ServedAt.unpowered_coordinates : W.row.X ∈ AT ∧ W.row.Y ∈ AT := by
  have hq : 0<r.rootPower p := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨(mem_physicalNormal _).mpr ⟨?_,(((mem_physicalNormal _).mp
    (T.raw_le_arithmeticNormal W.row.X_mem)).2).of_pow hq⟩,
    (mem_physicalNormal _).mpr ⟨W.otherCoordinate,(((mem_physicalNormal _).mp
    (T.raw_le_arithmeticNormal W.row.Y_mem)).2).of_pow hq⟩⟩
  rw [W.firstCoordinate]
  exact W.arithmetic.ge (mem_adjoin_simple_self S.fields.arithmetic W.root)

/-- At every arithmetic point over the old endpoint, the powered
coordinates of this particular firing have residues (1,0) and (0,1).
The points live in its arithmetic normalization inside the common field. -/
theorem ServedAt.powered_sheets [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω] (positive : 0<r.power) (hz : z ∈ AS) (P : AS →+* κ)
    (vanish : P ⟨z,hz⟩=0) :
    let B : AT := ⟨W.row.X^r.rootPower p,T.raw_le_arithmeticNormal W.row.X_mem⟩
    let C' : AT := ⟨W.row.Y^r.rootPower p,T.raw_le_arithmeticNormal W.row.Y_mem⟩
    ∃ α β : AT →+* κ, α.comp (Subring.inclusion W.arithmeticNormal_le)=P ∧
      β.comp (Subring.inclusion W.arithmeticNormal_le)=P ∧ α B=1 ∧ β C'=1 := by
  let topS := Subring.inclusion S.arithmeticNormal_le_geometric
  let topT := Subring.inclusion T.arithmeticNormal_le_geometric
  let ES := physicalNormalEquiv S.fields.geometric
  let ET := physicalNormalEquiv T.fields.geometric
  have geo : (GS).toSubring ≤ (GT).toSubring := fun _ hw => (mem_physicalNormal _).mpr
    ⟨W.extension.geometric ((mem_physicalNormal _).mp hw).1,((mem_physicalNormal _).mp hw).2⟩
  let X := topT (⟨_,W.unpowered_coordinates.1⟩ : AT)
  let Y := topT (⟨_,W.unpowered_coordinates.2⟩ : AT)
  let b : AT := ⟨_,T.raw_le_arithmeticNormal W.row.X_mem⟩
  let c : AT := ⟨_,T.raw_le_arithmeticNormal W.row.Y_mem⟩
  have hh : (ES W.preparation.T)^r.rootPower p=(topS ⟨z,hz⟩)^r.power := by
    apply Subtype.ext
    change ((W.preparation.T:S.fields.geometric):Ω)^r.rootPower p=z^r.power
    rw [← W.row.endpoint_root,W.endpointParameter]
    exact congrArg (fun a : S.fields.geometric => (a:Ω)^r.rootPower p) W.preparation.T_eq.symm
  apply powered_sheets_under_integral_constants W.arithmeticNormal_le geo S.arithmeticNormal_le_geometric
    T.arithmeticNormal_le_geometric S.normalImages_integral ⟨z,hz⟩ (ES W.preparation.T) X Y b c
    (r.rootPower p) r.power positive hh (Subtype.ext rfl) (Subtype.ext rfl) _ P vanish
  intro g hv
  let g' := g.comp ES.toRingHom
  obtain ⟨x,y,hx,hy,α,β,hα,hβ,_,ay,bx,_⟩ := W.geometric_sheets g' hv
  have fixes (f : integralClosure C[X] T.fields.geometric →+* κ)
      (hf : f.comp W.extension.normalMap.toRingHom=g') :
      (f.comp ET.symm.toRingHom).comp (Subring.inclusion geo)=g :=
    physicalNormal_fixes _ _ geo W.extension.normalMap.toRingHom (fun _ => rfl) g f hf
  refine ⟨β.comp ET.symm.toRingHom,α.comp ET.symm.toRingHom,fixes _ hβ,fixes _ hα,?_,?_⟩
  · change β (ET.symm X)=1
    have hval : ET x=X := Subtype.ext hx
    rw [← hval,ET.symm_apply_apply,bx]
  · change α (ET.symm Y)=1
    have hval : ET y=Y := Subtype.ext hy
    rw [← hval,ET.symm_apply_apply,ay]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
