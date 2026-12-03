import HereditaryAtomicity.PrimeCounterexample.MixedJointSymmetric
import Mathlib.FieldTheory.Galois.Basic

/-! # Isolated transpositions after extending the constants of a line

The subgroup fixing a normal extension of the constants is normal even
when that extension contains purely inseparable elements. In a full product
of symmetric groups, its isolated inertia transpositions generate every
factor by conjugation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedGeometricSubgroup

open Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Finite (X i)] [∀ i, DecidableEq (X i)]

theorem eq_top_of_isolated_swaps (N : Subgroup (∀ i, Perm (X i))) (hn : N.Normal)
    (hs : ∀ i, ∃ s : Perm (X i), s.IsSwap ∧ Pi.mulSingle i s ∈ N) : N = ⊤ := by
  have single (i : ι) (s : Perm (X i)) : Pi.mulSingle i s ∈ N := by
    induction s using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy hf =>
      rw [Pi.mulSingle_mul]
      apply N.mul_mem _ hf
      obtain ⟨_, ⟨a,b,hab,rfl⟩, h⟩ := hs i
      obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_swap hab hxy)
      have hc := hn.conj_mem _ h (Pi.mulSingle i u)
      convert hc using 1
      funext j
      by_cases hij : j = i
      · subst j
        simpa using hu.symm
      · simp [Pi.mulSingle_eq_of_ne hij]
  apply top_unique
  intro f _
  rw [← Finset.noncommProd_mulSingle f]
  exact Finset.noncommProd_induction _ _ _ (· ∈ N) (fun _ _ => N.mul_mem) N.one_mem
    (fun i _ => single i (f i))

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Every independent permutation of the roots is realized by an automorphism
fixing the extended constant field, if inertia over that field supplies one
isolated transposition on each label. -/
theorem surjective_over_normal_constants (B : IntermediateField F Ω) [Normal F B]
    (act : (Ω ≃ₐ[F] Ω) →* ∀ i, Perm (X i)) (hall : Function.Surjective act)
    (hbranch : ∀ i, ∃ t : Ω ≃ₐ[B] Ω, ∃ s : Perm (X i),
      s.IsSwap ∧ act (t.restrictScalars F) = Pi.mulSingle i s) :
    Function.Surjective (fun t : Ω ≃ₐ[B] Ω => act (t.restrictScalars F)) := by
  let N := B.fixingSubgroup.map act
  have hb : B.fixingSubgroup.Normal := by
    rw [← B.restrictNormalHom_ker]
    infer_instance
  have hn : N.Normal := hb.map act hall
  have ht : N = ⊤ := eq_top_of_isolated_swaps N hn fun i => by
    obtain ⟨t,s,hs,he⟩ := hbranch i
    refine ⟨s,hs,t.restrictScalars F,?_,he⟩
    exact (B.mem_fixingSubgroup_iff _).mpr fun a ha => t.commutes ⟨a,ha⟩
  intro f
  have hf : f ∈ N := ht ▸ Subgroup.mem_top f
  obtain ⟨t,ht,hf⟩ := hf
  let u : Ω ≃ₐ[B] Ω := { t.toRingEquiv with
    commutes' := fun a => (B.mem_fixingSubgroup_iff _).mp ht a.val a.property }
  exact ⟨u,hf⟩

end HereditaryAtomicity.PrimeCounterexample.MixedGeometricSubgroup
