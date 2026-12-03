import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalRegistration
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorCutoff
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalFraction

/-! # Every dividend reaches every sufficiently late registered ordinary computation -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [CharP Ω p]
local notation "k" => ZMod p
variable {S : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (S i) i)
    (steps : ∀ i,ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))

/-- A seed multiple and its cofactor already occur in a single stage.
Both persist through every later pure extension, while the chosen numbering
automatically registers the same dividend in the later finite tests. -/
theorem PhysicalRun.eventually_registered_scalar (code : Ω ↪ ℕ)
    (finite : ∀ (j : ℕ) (a : (steps j).before.raw) (b : k[X]),
      a≠0 → b≠0 → b.natDegree ≤ j → a∣algebraMap k[X] (steps j).before.raw b →
      a ∈ (steps j).before.registered code j →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        ((steps j).before.rawEquiv a) (steps j).ordinaryRatio)
    (f : ring (completeOrders S H steps)) (hf : f≠0) :
    ∃ c, ∀ j ≥ c, ∀ fj : (S j).order, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize k)
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio := by
  let A := completeOrders S H steps
  obtain ⟨t,ht⟩ := (mem_ring A).mp f.property
  let old : A t := ⟨f,ht⟩
  have nz : old≠0 := fun zero => hf (Subtype.ext (congrArg (fun v : A t => (v:Ω)) zero))
  let : Module.Finite k[X] (A t) := (S t).order_finite
  obtain ⟨b,start,hb,mult,covered⟩ := exists_dividend_registration («k» := k) code
    ⟨(A t).val,Subtype.val_injective⟩ old nz (Algebra.IsIntegral.isIntegral (R := k[X]) old)
  refine ⟨max t start,?_⟩
  intro j hj fj same
  let U := (steps j).before
  let inc := (Subalgebra.inclusion (steps j).pure.inclusion).comp
    (Subalgebra.inclusion (A.monotone ((le_max_left t start).trans hj)))
  let lift := U.rawEquiv.symm.toAlgHom.comp inc
  have eq : inc old=Subalgebra.inclusion (steps j).pure.inclusion fj := Subtype.ext same.symm
  have val : ((lift old:U.fields.arithmetic):Ω)=(old:Ω) := by
    have v := U.rawEquiv.apply_symm_apply (inc old)
    exact congrArg (fun a : U.order => (a:Ω)) v
  obtain ⟨deg,reg⟩ := covered j ((le_max_right t start).trans hj)
  have hf' : lift old≠0 := fun zero => hf (Subtype.ext (val.symm.trans
    (congrArg (fun a : U.raw => ((a:U.fields.arithmetic):Ω)) zero)))
  have hd := map_dvd lift mult
  rw [lift.commutes] at hd
  have result := finite j (lift old) b hf' hb deg hd (reg
    ⟨fun a : U.raw => ((a:U.fields.arithmetic):Ω),Subtype.val_injective.comp Subtype.val_injective⟩ _ val)
  have image : (steps j).before.rawEquiv (lift old)=Subalgebra.inclusion (steps j).pure.inclusion fj :=
    (U.rawEquiv.apply_symm_apply (inc old)).trans eq
  rwa [image] at result

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
