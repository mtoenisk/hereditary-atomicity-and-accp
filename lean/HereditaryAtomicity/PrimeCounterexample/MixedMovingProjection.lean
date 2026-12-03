import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
import HereditaryAtomicity.PrimeCounterexample.MixedReverseProjection

/-! # Faithful finite projection onto a moving endpoint and the retained coordinates

An embedded polynomial seed supplies the required transcendence degree at every
stage. Finiteness of the moving arithmetic projection persists upon adjoining the
geometric constants. The resulting polynomial map sends its distinguished
variable to the actual endpoint in the literal geometric stage.
-/

noncomputable section

open scoped Polynomial
namespace HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection

variable {k U : Type*} [Field k] [Field U] [Algebra k U] {d : ℕ}
variable {G : Subalgebra k U} (e : G) (u : Fin d → G)

def map : (MvPolynomial (Fin d) k)[X] →ₐ[k] G :=
  (MvPolynomial.aeval (Fin.cons e u)).comp (MvPolynomial.finSuccEquiv k d).symm.toAlgHom

@[simp] theorem map_X : map e u Polynomial.X = e := by
  change MvPolynomial.aeval _ ((MvPolynomial.finSuccEquiv k d).symm Polynomial.X) = _
  rw [← MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
  simp

@[simp] theorem map_C_X (j : Fin d) : map e u (Polynomial.C (MvPolynomial.X j)) = u j := by
  change MvPolynomial.aeval _ ((MvPolynomial.finSuccEquiv k d).symm _) = _
  rw [← MvPolynomial.finSuccEquiv_X_succ, AlgEquiv.symm_apply_apply]
  simp

theorem map_C_transverse (θ : k) :
    map e u (Polynomial.C (MixedOrdinary.transverse θ (fun j : Fin d =>
      (MvPolynomial.X j : MvPolynomial (Fin d) k)))) = MixedOrdinary.transverse θ u := by
  unfold MixedOrdinary.transverse
  simp only [map_sum,map_mul,map_C_X]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * u j) ((map e u).commutes (θ ^ (j : ℕ)))

theorem map_range : (map e u).range = Algebra.adjoin k (insert e (Set.range u)) := by
  rw [← Fin.range_cons, Algebra.adjoin_range_eq_range_aeval]
  ext z
  show (∃ a, MvPolynomial.aeval (Fin.cons e u) ((MvPolynomial.finSuccEquiv k d).symm a) = z) ↔ _
  exact ⟨fun ⟨a,ha⟩ => ⟨_,ha⟩,fun ⟨b,hb⟩ => ⟨(MvPolynomial.finSuccEquiv k d) b,by simpa using hb⟩⟩

theorem map_finite (fin : Module.Finite (Algebra.adjoin k (insert e (Set.range u))) G) :
    (map e u).toRingHom.Finite := by
  let f := map e u
  have hf : Module.Finite f.range G := by rw [map_range]; exact fin
  exact (show f.range.val.toRingHom.Finite from hf).comp
    (RingHom.Finite.of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective)

theorem map_injective (fixed : MvPolynomial (Fin (d+1)) k →ₐ[k] G)
    (hfixed : Function.Injective fixed)
    (fin : Module.Finite (Algebra.adjoin k (insert e (Set.range u))) G) :
    Function.Injective (map e u) := by
  have hi := (MvPolynomial.algebraicIndependent_X (Fin (d+1)) k).map' hfixed
  have hd : ((d+1 : ℕ) : Cardinal) ≤ Algebra.trdeg k G := by
    simpa using hi.lift_cardinalMk_le_trdeg
  have ht := MixedProjection.block_transcendenceBasis_of_finite G (Fin.cons e u) (by rw [Fin.range_cons]; exact fin) hd
  exact (algebraicIndependent_iff_injective_aeval.mp ht.1).comp (MvPolynomial.finSuccEquiv k d).symm.injective

section Constants

variable {l : Type*} [Field l] [Algebra k l] [Algebra l U] [topTower : IsScalarTower k l U]
variable (A : Subring U) [Algebra k A] [oldTower : IsScalarTower k A U] [integral : Algebra.IsIntegral k l]

include oldTower topTower integral in
/-- All actual scalar combinations in the geometric stage are integral over the
old ring, even when the full constant extension is infinite. -/
theorem oldMap_isIntegral : (MixedCommonImage.oldMap l A).IsIntegral := by
  let G := MixedCommonImage.Stage l A
  let := MixedCommonImage.oldAlgebra l A
  let incl : G →ₐ[A] U := { G.val.toRingHom with commutes' := fun _ => rfl }
  intro x
  apply (isIntegral_algHom_iff incl Subtype.val_injective).mp
  change (x : U) ∈ integralClosure A U
  have hG : ∀ z ∈ G, z ∈ integralClosure A U := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha => exact isIntegral_algebraMap (x := (⟨a,ha⟩ : A))
    | algebraMap c =>
        exact ((Algebra.IsIntegral.isIntegral (R := k) c).map (IsScalarTower.toAlgHom k l U)).tower_top
    | add a b _ _ ha hb => exact (integralClosure A U).add_mem ha hb
    | mul a b _ _ ha hb => exact (integralClosure A U).mul_mem ha hb
  exact hG _ x.property

theorem geometric_finite [Algebra.FiniteType l (MixedCommonImage.Stage l A)]
    (X : Set A) (fin : Module.Finite (Algebra.adjoin k X) A) :
    Module.Finite (Algebra.adjoin l ((MixedCommonImage.oldMap l A) '' X)) (MixedCommonImage.Stage l A) := by
  let G := MixedCommonImage.Stage l A
  let j := MixedCommonImage.oldMap l A
  let T := Algebra.adjoin l (j '' X)
  let := fin
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨MixedProjection.integral_over_mapped_coordinates (k := k) (l := l) j (oldMap_isIntegral (k := k) (l := l) A) X
    inferInstance T (fun c => ?_) (fun z hz => Algebra.subset_adjoin ⟨z,hz,rfl⟩),
    Algebra.FiniteType.of_restrictScalars_finiteType l T G⟩
  have he : j (algebraMap k A c) = algebraMap l G (algebraMap k l c) := by
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply k A U c).symm.trans (IsScalarTower.algebraMap_apply k l U c)
  exact he ▸ T.algebraMap_mem _

end Constants

end HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection
