import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalJetTransfer
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverSchedule

/-! # A point where every ratio in one physical history is invertible -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

/-- At a point of the last endpoint, all earlier endpoints vanish. The
constant terms of the signed equations then force all the ratios to be
units in this residue field, simultaneously for the entire finite batch. -/
theorem exists_point_for_all_request_blocks {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (i : ℕ) (e : Fin (i+2) → A) (y : Fin (i+1) → A)
    (mul : ∀ j : Fin (i+1),e j.castSucc=e j.succ*y j)
    (proper : ¬IsUnit (e (Fin.last (i+1))))
    (separate : ∀ (β : A →ₐ[k] AlgebraicClosure k) (j : Fin (i+1)), β (y j)=0 → β (e j.succ)≠0) :
    ∃ β : A →ₐ[k] AlgebraicClosure k, (∀ a,β (e a)=0) ∧ (∀ a,β (y a)≠0) ∧
      ∀ r : RawRequest i, β (r.block (fun j => if hj : j < i+1 then y ⟨j,hj⟩ else 1))≠0 := by
  obtain ⟨Q,hQ,hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr proper)
  let : Field (A ⧸ Q) := Ideal.Quotient.field Q
  let : Module.Finite k (A ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k _
  let : Module.IsTorsionFree k (A ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap k _).injective
  let : Algebra.IsAlgebraic k (A ⧸ Q) := Algebra.IsAlgebraic.of_finite k (A ⧸ Q)
  let f := IsAlgClosed.lift (R := k) (S := A ⧸ Q) (M := AlgebraicClosure k)
  let β := f.comp (Ideal.Quotient.mkₐ k Q)
  have last : β (e (Fin.last (i+1)))=0 := (map_eq_zero_iff f f.injective).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have endpoints (a : Fin (i+2)) : β (e a)=0 := by
    induction a using Fin.reverseInduction with
    | last => exact last
    | cast j hj => rw [mul j,map_mul,hj,zero_mul]
  have ratios (a : Fin (i+1)) : β (y a)≠0 := fun h => separate β a h (endpoints a.succ)
  refine ⟨β,endpoints,ratios,?_⟩
  intro r
  rw [RawRequest.block,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj),map_pow]
  exact pow_ne_zero _ (ratios _)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
