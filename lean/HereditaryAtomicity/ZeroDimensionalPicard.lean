import HereditaryAtomicity.ZeroDimensionalIdempotents
import Mathlib.RingTheory.PicardGroup

/-!
# Invertible modules over zero-dimensional rings

The dimension-one Picard criterion uses the fact that every invertible module over a zero-dimensional
commutative ring is free of rank one. We patch finite evaluation pairings using
orthogonal idempotents. No reducedness, Noetherianity or finite spectrum is assumed.
-/

noncomputable section
namespace HereditaryAtomicity
open scoped BigOperators

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- Orthogonal idempotents patch finitely many evaluation pairings into a unimodular one. -/
theorem exists_evaluation_eq_one_of_orthogonal
    (f : ι → Module.Dual R M) (m : ι → M) (e : ι → R)
    (he : CompleteOrthogonalIdempotents e)
    (hmem : ∀ i, e i ∈ Ideal.span {f i (m i)}) :
    ∃ (g : Module.Dual R M) (x : M), g x = 1 := by
  classical
  choose r hr using fun i => Ideal.mem_span_singleton'.mp (hmem i)
  let g : Module.Dual R M := ∑ i, (e i * r i) • f i
  let x : M := ∑ i, e i • m i
  have hpair (i j : ι) : e j * (e i * r i * f i (m j)) =
      if i = j then e i else 0 := by
    calc
      e j * (e i * r i * f i (m j)) = (e i * e j) * (r i * f i (m j)) := by ring
      _ = if i = j then e i else 0 := by
        rw [he.mul_eq]
        split_ifs with h
        · subst j
          rw [hr i, (he.idem i).eq]
        · simp
  refine ⟨g, x, ?_⟩
  simp only [g, x, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  simpa only [hpair, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using he.complete

/-- A unimodular evaluation in an invertible module is a rank-one trivialization. -/
theorem invertible_linearEquiv_of_evaluation_eq_one [Module.Invertible R M]
    (g : Module.Dual R M) (x : M) (h : g x = 1) : Nonempty (M ≃ₗ[R] R) := by
  have hg : Function.Surjective g := by
    intro r
    exact ⟨r • x, by simp [h]⟩
  exact ⟨LinearEquiv.ofBijective g (Module.Invertible.bijective_of_surjective hg)⟩


variable (R M) [Ring.KrullDimLE 0 R] [Module.Invertible R M]

/-- Every invertible module over a zero-dimensional commutative ring is
isomorphic to the ring. The assertion includes rings with nilpotents. -/
theorem invertible_linearEquiv_of_dimension_zero : Nonempty (M ≃ₗ[R] R) := by
  classical
  obtain ⟨s, hs⟩ := ((Module.Invertible.linearEquiv R M).symm 1).exists_finset
  replace hs : 1 = ∑ i ∈ s, i.1 i.2 := by
    simpa [LinearEquiv.symm_apply_eq, Module.Invertible.linearEquiv] using hs
  have hsum : ∑ i : s, i.val.1 i.val.2 = 1 := by
    exact (s.sum_coe_sort (fun i : Module.Dual R M × M => i.1 i.2)).trans hs.symm
  obtain ⟨e, he, hmem⟩ := exists_completeOrthogonalIdempotents_subordinate_of_sum_eq_one
    (fun i : s => i.val.1 i.val.2) hsum
  obtain ⟨g, x, hgx⟩ := exists_evaluation_eq_one_of_orthogonal
    (fun i : s => i.val.1) (fun i : s => i.val.2) e he hmem
  exact invertible_linearEquiv_of_evaluation_eq_one g x hgx

/-- The zero-dimensional Picard-triviality theorem in the form used for I/I². -/
theorem invertible_free_of_dimension_zero : Module.Free R M :=
  Module.Invertible.free_iff_linearEquiv.mpr (invertible_linearEquiv_of_dimension_zero R M)

/-- An actual generator of an invertible module over a zero-dimensional ring. -/
theorem invertible_exists_generator_of_dimension_zero :
    ∃ m : M, Function.Surjective (fun r : R => r • m) := by
  obtain ⟨e⟩ := invertible_linearEquiv_of_dimension_zero R M
  refine ⟨e.symm 1, fun m => ⟨e m, ?_⟩⟩
  apply e.injective
  simp

/-- The Picard group of an arbitrary zero-dimensional commutative ring is trivial. -/
theorem picard_subsingleton_of_dimension_zero : Subsingleton (CommRing.Pic R) := by
  apply CommRing.Pic.subsingleton_iff.mpr
  intro N _ _ hN
  let := hN
  exact invertible_free_of_dimension_zero R N

end HereditaryAtomicity
