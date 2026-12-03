import HereditaryAtomicity.PrimeCounterexample.NonnormalBatchRows

/-! # Reading a scheduled request from the actual finite history -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
variable {base S T : PhysicalStage p C Ω} {i : ℕ} {e h : RawRequest i → base.raw}
    {cut : PhysicalStage p C Ω → ℕ} {rows : List (RawRequest i)}

namespace BatchPath

/-- All earlier integral models embed in the final one with their original
scale, regardless of the number of firings after them. -/
theorem extension (a : BatchPath base e h cut S T rows) : BatchExtension S T := by
  induction a with
  | nil => exact .refl _
  | idle _ _ ih => exact ih
  | fire step _ ih => exact step.extension.trans ih

/-- Locate the selected row and both of its actual adjacent stages, even
when its position is between two other eligible requests. -/
theorem has_served_step (a : BatchPath base e h cut S T rows) (r : RawRequest i)
    (hr : r ∈ rows) (ready : Nonempty (Eligible base e h r)) :
    ∃ M N : PhysicalStage p C Ω, Nonempty (BatchExtension S M) ∧
      Nonempty (ServedAt r ((e r:base.fields.arithmetic):Ω) ((h r:base.fields.arithmetic):Ω) (cut M) M N) ∧
      Nonempty (BatchExtension N T) := by
  induction a with
  | nil => exact False.elim (List.not_mem_nil hr)
  | idle no rest ih =>
    rcases List.mem_cons.mp hr with H|H
    · exact False.elim (no (H ▸ ready))
    · exact ih H
  | @fire S M T r' tail step rest ih =>
    rcases List.mem_cons.mp hr with H|H
    · subst r'
      exact ⟨S,M,⟨.refl S⟩,⟨step⟩,⟨rest.extension⟩⟩
    · obtain ⟨U,V,⟨first⟩,row,last⟩ := ih H
      exact ⟨U,V,⟨step.extension.trans first⟩,row,last⟩

theorem contains_eligible_firing (a : BatchPath base e h cut S T (finiteRequests i).toList)
    (r : RawRequest i) (ready : Nonempty (Eligible base e h r)) :
    ∃ M N : PhysicalStage p C Ω, Nonempty (BatchExtension S M) ∧
      Nonempty (ServedAt r ((e r:base.fields.arithmetic):Ω) ((h r:base.fields.arithmetic):Ω) (cut M) M N) ∧
      Nonempty (BatchExtension N T) :=
  a.has_served_step r (Finset.mem_toList.mpr (Finset.mem_univ _)) ready

end BatchPath

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
