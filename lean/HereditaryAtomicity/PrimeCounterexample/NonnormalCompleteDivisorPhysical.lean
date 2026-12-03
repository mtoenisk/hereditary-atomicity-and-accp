import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorBoundary
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPhysical

/-! # Size gaps and contraction on the actual completed affine orders -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
local notation "k" => ZMod p

/-- The true size gap and contraction fields produced by a pure or fired
step give an intrinsic gap on the two embedded affine orders. -/
theorem PhysicalStage.rawGap_of_boundary {S T : PhysicalStage p C Ω}
    (inc : S.order≤T.order) (boundary : T.ArithmeticBoundary)
    (contract : ∀ a : S.fields.arithmetic, (a:Ω)∈T.order ↔ a∈S.raw)
    (small : ∀ a : T.raw, T.scale*(T.boundary (Subfield.inclusion T.fields.contains a)).log≤1 →
      ((a:T.fields.arithmetic):Ω)∈S.order) : RawGap S.order T.order (completeSize k) := by
  let : FiniteDimensional (RatFunc k) T.fields.arithmetic := T.finiteArithmetic
  refine ⟨inc,?_,?_⟩
  · rintro ⟨_,a,ha,rfl⟩ hs
    apply small ⟨a,ha⟩
    have H := completeSize_eq_scale_log T.fields.arithmetic T.arithmeticValuation boundary.norm T.scale boundary.scale a
    change completeSize k (a:Ω)<1 at hs
    rw [H] at hs
    exact_mod_cast hs.le
  · intro x hx hT
    have raw : (S.order:Set Ω) ⊆ S.fields.arithmetic.toSubfield := by
      rintro _ ⟨a,_,rfl⟩
      exact a.property
    let a : S.fields.arithmetic := ⟨x,Subfield.closure_le.mpr raw hx⟩
    exact ⟨a,(contract a).mp hT,rfl⟩

/-- The seed coordinate has its prescribed weight on every finite model
whose chosen arithmetic boundary realizes the absolute norm. -/
theorem PhysicalStage.seed_size (S : PhysicalStage p C Ω) (h : S.ArithmeticBoundary) :
    S.scale*(S.arithmeticValuation (algebraMap k[X] S.fields.arithmetic X)).log=8 := by
  let K := S.fields.arithmetic
  let : FiniteDimensional (RatFunc k) K := S.finiteArithmetic
  apply complete_seed_normalization K S.arithmeticValuation h.norm S.scale h.scale (algebraMap k[X] K X)
  change algebraMap K Ω (algebraMap k[X] K X)=_
  rw [← IsScalarTower.algebraMap_apply k[X] K Ω,IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω,
    RatFunc.algebraMap_X]

/-- The residue certificate on the physical arithmetic boundary gives the
constant term at every possible cutoff in the completed raw union. -/
theorem PhysicalStage.constant_of_zero_size [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
    (S : PhysicalStage p C Ω) (boundary : S.ArithmeticBoundary) (x : S.order)
    (hx : x≠0) (hz : completeSize k (x:Ω)=0) : ∃ c : k, algebraMap k Ω c=(x:Ω) := by
  let : Module.Finite k[X] S.raw := S.finiteRaw
  let : FiniteDimensional (RatFunc k) S.fields.arithmetic := S.finiteArithmetic
  obtain ⟨a,ha,eq⟩ := x.property
  have h : (a:Ω)=(x:Ω) := eq
  have nz : a≠0 := fun hz => hx (Subtype.ext (h.symm.trans (congrArg Subtype.val hz)))
  have hi : IsIntegral k[X] (a:Ω) := ((Algebra.IsIntegral.isIntegral (⟨a,ha⟩:S.raw)).map S.raw.val).map
    (IsScalarTower.toAlgHom k[X] S.fields.arithmetic Ω)
  obtain ⟨c,hc⟩ := constant_of_completeSize_zero S.fields.arithmetic S.arithmeticValuation boundary.norm
    S.scale_pos boundary.scale boundary.residue (fun b ib => S.nonnegative (Subfield.inclusion S.fields.contains b) ib)
    a nz hi (by rwa [h])
  exact ⟨c,hc.trans h⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
