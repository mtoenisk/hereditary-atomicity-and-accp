import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalHistory
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalStage
import HereditaryAtomicity.PrimeCounterexample.NonnormalPreparedBatch

/-! # Running the complete finite list after an ordinary extension -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

attribute [local instance] Polynomial.algebra

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

variable (base : PhysicalStage p C Ω) {i : ℕ} (e h : RawRequest i → base.raw)
variable (cut : PhysicalStage p C Ω → ℕ)

/-- Recompute the prime cutoff on each intermediate field. The complete
history includes one row for every eligible request in the original
list and preserves the initial values of its endpoint and block. -/
theorem exists_batch_path [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [CharP Ω p]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    (rows : List (RawRequest i)) (S : PhysicalStage p C Ω) (inc : BatchExtension base S) :
    ∃ T, Nonempty (BatchExtension base T) ∧ Nonempty (BatchPath base e h cut S T rows) := by
  induction rows generalizing S with
  | nil => exact ⟨S,⟨inc⟩,⟨.nil S⟩⟩
  | cons r tail ih =>
    classical
    by_cases ready : Nonempty (Eligible base e h r)
    · obtain ⟨a,ha,hb⟩ := ready
      let b := a.map inc
      obtain ⟨M,u,L,prime,big,⟨move⟩,arith,geom,sarith,sgeom,scale,_,v,contract,small,row,hX,hY,hT,hg,hs,hL,hm,hd,hf⟩ :=
        S.fire r b.endpoint b.block b.endpoint_ne b.t b.g b.s b.s_pos b.endpoint_power b.block_power
          b.separating b.T b.H b.z b.nonzero_T b.nonzero_z b.T_eq b.H_eq b.zeros b.fires (cut S)
      obtain ⟨T,reaches,⟨rest⟩⟩ := ih M (inc.trans move)
      refine ⟨T,reaches,⟨.fire ?_ rest⟩⟩
      rw [← ha,← hb]
      exact ⟨move,u,L,prime,big,arith,geom,sarith,sgeom,scale,v,contract,small,row,b,
        hX,hY,hT,hg,hs,hL,hm,hd,hf⟩
    · obtain ⟨T,reaches,⟨rest⟩⟩ := ih S inc
      exact ⟨T,reaches,⟨.idle ready rest⟩⟩

/-- The literal enumeration of the finite schedule admits a run from
its postordinary state, with a checked operation at every firing. -/
theorem exists_full_batch [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [CharP Ω p]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω] :
    ∃ T, Nonempty (BatchExtension base T) ∧
      Nonempty (BatchPath base e h cut base T (finiteRequests i).toList) :=
  exists_batch_path base e h cut _ base (.refl base)

variable {S : PhysicalStage p C Ω}

/-- All eligible requests with these actual historical coordinates fire
after the ordinary move, and the same history continues in the final
raw order of the batch. -/
theorem PhysicalHistory.batch [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [CharP Ω p]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    (H : PhysicalHistory S (i+1)) (cut : PhysicalStage p C Ω → ℕ) :
    ∃ T : PhysicalStage p C Ω, ∃ entry : BatchExtension S T,
      Nonempty (BatchPath S H.requestEndpoint H.requestBlock cut S T (finiteRequests i).toList) ∧
      ∀ r : RawRequest i, Nonempty (Eligible S H.requestEndpoint H.requestBlock r) →
        ∃ M N : PhysicalStage p C Ω, Nonempty (BatchExtension S M) ∧
          Nonempty (ServedAt r ((H.requestEndpoint r:S.fields.arithmetic):Ω)
            ((H.requestBlock r:S.fields.arithmetic):Ω) (cut M) M N) ∧ Nonempty (BatchExtension N T) ∧
          (((H.map entry.raw).e (Fin.last (i+1)):T.fields.arithmetic):Ω)=((H.e (Fin.last (i+1)):S.fields.arithmetic):Ω) := by
  obtain ⟨T,⟨entry⟩,⟨path⟩⟩ := exists_full_batch S H.requestEndpoint H.requestBlock cut
  refine ⟨T,entry,⟨path⟩,?_⟩
  intro r ready
  obtain ⟨M,N,pre,row,post⟩ := path.contains_eligible_firing r ready
  exact ⟨M,N,pre,row,post,PhysicalStage.liftRaw_val _ _⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
