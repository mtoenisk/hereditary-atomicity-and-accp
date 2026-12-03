import HereditaryAtomicity.PrimeCounterexample.MixedCommonSplittingField
import HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

/-! # Compatible common splitting fields inside the stage closure

Old and new label fields already live inside one algebraic closure. Adjoining
their actual images, the fixed constants, and all specialized roots preserves
those embeddings without choosing an automorphism for any label.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedCommonSplitting

open IntermediateField Polynomial Module
open scoped Polynomial IntermediateField

noncomputable section

variable {K U I C : Type*} [Field K] [Field U] [Algebra K U]
  (E F : IntermediateField K U) (H : I → IntermediateField F U) (P : C → I → F[X])

/-- All constants and all geometric roots in the original ambient field. -/
def ambient : IntermediateField F U :=
  (adjoin F (E : Set U) ⊔ ⨆ i, H i) ⊔ ⨆ p : C × I, adjoin F ((P p.1 p.2).rootSet U)

theorem finite_ambient [Fintype I] [Fintype C] [Finite K] [FiniteDimensional K E] [Algebra.IsAlgebraic K U]
    [∀ i, FiniteDimensional F (H i)] : FiniteDimensional F (ambient E F H P) := by
  classical
  let : Finite E := Module.finite_of_finite K
  have : FiniteDimensional F (adjoin F (E : Set U)) := finiteDimensional_adjoin fun x _ =>
    (Algebra.IsIntegral.isIntegral (R := K) x).tower_top
  have (p : C × I) : FiniteDimensional F (adjoin F ((P p.1 p.2).rootSet U)) :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  unfold ambient
  infer_instance

/-- The chosen field splits every member of the prescribed polynomial family. -/
theorem splits_ambient [IsAlgClosed U] (c : C) (i : I) :
    ((P c i).map (algebraMap F (ambient E F H P))).Splits := by
  apply IntermediateField.splits_of_splits (IsAlgClosed.splits ((P c i).map (algebraMap F U)))
  intro x hx
  apply (show adjoin F ((P c i).rootSet U) ≤ ambient E F H P from
    (le_iSup (fun p : C × I => adjoin F ((P p.1 p.2).rootSet U)) (c,i)).trans le_sup_right)
  exact subset_adjoin F _ hx

/-- The fixed field of constants uses its original image in the stage closure. -/
def fixedInclusion : E →ₐ[K] (ambient E F H P).restrictScalars K :=
  inclusion (fun _ hx => (show adjoin F (E : Set U) ≤ ambient E F H P from
    le_sup_left.trans le_sup_left) (subset_adjoin F _ hx))

/-- Each growing residue field embeds through its original image in the closure. -/
def growingInclusion (i : I) : H i →ₐ[F] ambient E F H P :=
  inclusion ((le_iSup H i).trans (le_sup_right.trans le_sup_left))

abbrev fixedAlgebra : Algebra E (ambient E F H P) := (fixedInclusion E F H P).toRingHom.toAlgebra

abbrev growingAlgebra (i : I) : Algebra (H i) (ambient E F H P) :=
  (growingInclusion E F H P i).toRingHom.toAlgebra

theorem fixedTower :
    letI := fixedAlgebra E F H P
    IsScalarTower K E (ambient E F H P) :=
  IsScalarTower.of_algHom (fixedInclusion E F H P)

theorem growingTower (i : I) :
    letI := growingAlgebra E F H P i
    IsScalarTower F (H i) (ambient E F H P) :=
  IsScalarTower.of_algHom (growingInclusion E F H P i)

/-- Both routes from an old residue coefficient give the very same element
of the ambient stage closure. -/
theorem old_coefficient_compatibility (L : I → IntermediateField K U)
    (hE : ∀ i, L i ≤ E) (hH : ∀ i, L i ≤ (H i).restrictScalars K) (i : I) (t : L i) :
    fixedInclusion E F H P (inclusion (hE i) t) =
      growingInclusion E F H P i (inclusion (hH i) t) := rfl

/-- In the scalar structures used by the affine chart, the two old-coefficient
maps agree pointwise without any extra condition on the field degrees. -/
theorem algebraMap_old_coefficient (L : I → IntermediateField K U)
    (hE : ∀ i, L i ≤ E) (hH : ∀ i, L i ≤ (H i).restrictScalars K) (i : I) (t : L i) :
    letI : Algebra (L i) E := (inclusion (hE i)).toRingHom.toAlgebra
    letI : Algebra (L i) (H i) := (inclusion (hH i)).toRingHom.toAlgebra
    letI := fixedAlgebra E F H P
    letI := growingAlgebra E F H P i
    algebraMap E (ambient E F H P) (algebraMap (L i) E t) =
      algebraMap (H i) (ambient E F H P) (algebraMap (L i) (H i) t) :=
  rfl

/-- A field of constants containing the given old fields, with the deck
order dividing its degree, as an actual intermediate field of the closure. -/
theorem exists_embedded_fixed_constants [Fintype I] [Finite K] [IsAlgClosed U]
    (L : I → IntermediateField K U) [∀ i, FiniteDimensional K (L i)]
    (M : ℕ) (hM : 0 < M) :
    ∃ T : IntermediateField K U, FiniteDimensional K T ∧ M ∣ finrank K T ∧ ∀ i, L i ≤ T := by
  classical
  obtain ⟨a, ha⟩ := CharTwoCounterexample.exists_constant_of_degree K M hM.ne'
  let e : AlgebraicClosure K →ₐ[K] U := IsAlgClosed.lift
  let s := e a
  have hs : IsIntegral K s := (Algebra.IsIntegral.isIntegral (R := K) a).map e
  let : FiniteDimensional K K⟮s⟯ := adjoin.finiteDimensional hs
  have hd : finrank K K⟮s⟯ = M := (adjoin.finrank hs).trans
    ((congrArg natDegree (minpoly.algHom_eq e e.injective a)).trans ha)
  let T := K⟮s⟯ ⊔ ⨆ i, L i
  refine ⟨T, inferInstance, ?_, fun i => (le_iSup L i).trans le_sup_right⟩
  rw [← hd]
  exact finrank_dvd_of_le_right (show K⟮s⟯ ≤ T from le_sup_left)

section PointLabels

variable {A : Type*} [CommRing A] (D : MixedConstantChoice.Labels A U)
    (S : Finset (A →+* U))

/-- The old and new coordinate fields of the actual scheduled stage are
related by the original inclusion of the tag values in the closure. -/
theorem old_coords_le : MixedConstantChoice.coords D K S ≤
    (MixedConstantChoice.coords D F S).restrictScalars K := by
  unfold MixedConstantChoice.coords
  rw [restrictScalars_adjoin_eq_sup]
  exact le_sup_right

/-- On each point, extending the constants preserves every evaluated element
of the old ring as an element of the new residue field. -/
theorem point_embed (u : A →+* U) (a : A) :
    inclusion (old_coords_le F D {u}) (MixedConstantChoice.point D K u a) =
      MixedConstantChoice.point D F u a := rfl

/-- Fix the constants for a stage in the original closure. This field
contains every old point field, and its degree is divisible both by the deck
period and by the common coordinate period used to choose the next constants. -/
theorem exists_chart_constants [Finite K] [IsAlgClosed U] [Algebra.IsAlgebraic K U]
    (M : ℕ) (hM : 0 < M) :
    ∃ T : IntermediateField K U, FiniteDimensional K T ∧ M ∣ finrank K T ∧
      finrank K (MixedConstantChoice.coords D K D.points) ∣ finrank K T ∧
      ∀ u : D.points, MixedConstantChoice.coords D K {u.val} ≤ T := by
  classical
  let A₀ := MixedConstantChoice.coords D K D.points
  have : FiniteDimensional K A₀ := MixedConstantChoice.finite_coords D K D.points
  obtain ⟨T, hT, hM', hsub⟩ := exists_embedded_fixed_constants (fun _ : Unit => A₀) M hM
  have hAT : A₀ ≤ T := hsub ()
  refine ⟨T, hT, hM', finrank_dvd_of_le_right hAT, fun u => ?_⟩
  refine le_trans (adjoin_le_iff.mpr ?_) hAT
  intro x hx
  obtain ⟨v, hv, hx'⟩ := Finset.mem_biUnion.mp hx
  obtain rfl := Finset.mem_singleton.mp hv
  exact subset_adjoin K _ (Finset.mem_biUnion.mpr ⟨u.val, u.property, hx'⟩)

end PointLabels
end
end HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedCommonSplitting
