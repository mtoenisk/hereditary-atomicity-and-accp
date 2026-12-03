import HereditaryAtomicity.PrimeCounterexample.MixedIntegralSpanning
import HereditaryAtomicity.PrimeCounterexample.MixedPlaneGenus

/-! # A uniform Riemann–Roch defect on the fibres of a fixed finite chart

Let B be finite over U[t,1/h]. For any specialization of U to a field k,
a field quotient of k(t) ⊗ B is generated as a vector space by the images
of the integral spanning family. Their fixed monic equations bound their
poles in terms of degₜ, independently of the specialization of U.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFamilyDefect
open Polynomial FunctionField FunctionField.Chart MixedIntegralSpanning MixedPlaneGenus
open scoped Polynomial RatFunc TensorProduct

private def height {U : Type*} [CommRing U] (P : Polynomial U[X]) : ℕ :=
  (Finset.range P.natDegree).sup fun j => (P.coeff j).natDegree

private theorem height_specialization {U k : Type*} [CommRing U] [Field k] (φ : U →+* k)
    (P : Polynomial U[X]) {j : ℕ} (hj : j < (P.map (mapRingHom φ)).natDegree) :
    ((P.map (mapRingHom φ)).coeff j).natDegree ≤ height P := by
  rw [coeff_map]
  exact (natDegree_map_le (p := P.coeff j)).trans (Finset.le_sup
    (f := fun n => (P.coeff n).natDegree) (Finset.mem_range.mpr (hj.trans_le natDegree_map_le)))

/-- Bound every divisor defect in every separable specialized curve field of
one finite chart. Both constants used here are chosen before the field and
the slope specialization. -/
theorem exists_uniform_defect (U T B : Type*) [CommRing U] [CommRing T] [CommRing B]
    [Algebra U[X] T] [Algebra U[X] B] [Algebra T B] [IsScalarTower U[X] T B]
    (h : U[X]) [IsLocalization.Away h T] [Module.Finite T B] :
    ∃ g : ℕ, ∀ (k : Type*) [Field k] (φ : U →+* k) [Algebra T k⟮X⟯],
      (∀ a : U[X], algebraMap T k⟮X⟯ (algebraMap U[X] T a) =
        algebraMap k[X] k⟮X⟯ (a.map φ)) →
      ∀ (K : Type*) [Field K] [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
        [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
        [Algebra.IsSeparable k⟮X⟯ K] (π : k⟮X⟯ ⊗[T] B →ₐ[k⟮X⟯] K),
        Function.Surjective π → ∀ D : DivisorA k K, defect k K D ≤ g := by
  classical
  obtain ⟨n,z,P,hspan,hmon⟩ := exists_integral_spanning_family U[X] T B h
  let H := Finset.univ.sup fun i => height (P i)
  refine ⟨H*n+1, ?_⟩
  intro k _ φ _ hφ K _ _ _ _ _ _ _ _ π hπ D
  let inc : B →ₐ[T] k⟮X⟯ ⊗[T] B := Algebra.TensorProduct.includeRight
  let ψ : B →+* K := π.toRingHom.comp inc.toRingHom
  have hc : ψ.comp (algebraMap U[X] B) = (algebraMap k[X] K).comp (mapRingHom φ) := by
    apply RingHom.ext
    intro a
    change π (inc (algebraMap U[X] B a)) = algebraMap k[X] K (a.map φ)
    rw [IsScalarTower.algebraMap_apply U[X] T B, inc.commutes,
      IsScalarTower.algebraMap_apply T k⟮X⟯ (k⟮X⟯ ⊗[T] B), π.commutes, hφ,
      ← IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
  let y i := ψ (z i)
  have hy i : aeval (y i) ((P i).map (mapRingHom φ)) = 0 := by
    change eval₂ (algebraMap k[X] K) _ _ = 0
    rw [eval₂_map, ← hc, ← hom_eval₂]
    exact (congrArg ψ (hmon i).2).trans (map_zero ψ)
  have hmem i : memRRspace k K (H • polarDivisor k K (XK k K)) (y i) :=
    root_mem_pole_space_of_monic k K _ _ ((hmon i).1.map _) (fun j hj =>
      (height_specialization φ (P i) hj).trans
        (Finset.le_sup (f := fun i => height (P i)) (Finset.mem_univ i))) (hy i)
  have hs := congrArg (Submodule.map π.toLinearMap) (span_baseChange (L := k⟮X⟯) z hspan)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr hπ] at hs
  change Submodule.span k⟮X⟯ (Set.range y) = ⊤ at hs
  obtain ⟨b,hb⟩ := exists_basis_from_spanning y hs
  have hbound := defect_le_of_basis_chart_poles k K b H (fun i => by
    obtain ⟨j, hj⟩ := hb i
    exact hj ▸ hmem j) D
  have hrank : Module.finrank k⟮X⟯ K ≤ n := by
    simpa using (finrank_le_of_span_eq_top (R := k⟮X⟯) hs)
  push_cast
  exact hbound.trans (by
    have h' : (H : ℤ) * Module.finrank k⟮X⟯ K ≤ H*n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrank) (Int.natCast_nonneg H)
    linarith [Int.natCast_nonneg (Module.finrank k⟮X⟯ K)])

end HereditaryAtomicity.PrimeCounterexample.MixedFamilyDefect
