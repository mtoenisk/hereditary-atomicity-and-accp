import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootIntegral
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The labelled ordered-root cover

The simultaneous affine chart has the disjoint union of the coordinates and
relations of the individual root frames. Maps out of its coordinate ring correspond
to families of algebra maps, which is the coproduct universal property.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra

open Polynomial

variable {ι R : Type*} [CommRing R] (P : ι → R[X])

abbrev Factor (i : ι) := MixedOrderedRootAlgebra.Chart (P i) (P i).natDegree
abbrev CoordIndex := Σ i, MixedOrderedRootAlgebra.Index (P i).natDegree

/-- The equations of one factor, expressed in the simultaneous coordinate system. -/
def relation (v : CoordIndex P) : MvPolynomial (CoordIndex P) R :=
  MvPolynomial.rename (Sigma.mk v.1) (MixedOrderedRootAlgebra.relation (P v.1) _ v.2)

/-- The simultaneous ordered-root algebra, with one frame for each label. -/
abbrev Chart := MvPolynomial (CoordIndex P) R ⧸ Ideal.span (Set.range (relation P))

instance chartFinitePresentation [Finite ι] : Algebra.FinitePresentation R (Chart P) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

/-- A coordinate on the simultaneous cover. -/
def coord (v : CoordIndex P) : Chart P := Ideal.Quotient.mk _ (MvPolynomial.X v)

/-- Inclusion of the algebra of one labelled frame. -/
def includeFactor (i : ι) : Factor P i →ₐ[R] Chart P := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range (relation P)))
  let f := q.comp (MvPolynomial.rename (Sigma.mk i))
  apply Ideal.Quotient.liftₐ _ f
  change Ideal.span _ ≤ RingHom.ker f.toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨v, rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨⟨i,v⟩, rfl⟩

@[simp] theorem includeFactor_coord (i : ι) (v : MixedOrderedRootAlgebra.Index (P i).natDegree) :
    includeFactor P i (MixedOrderedRootAlgebra.coord (P i) _ v) = coord P ⟨i, v⟩ :=
  congrArg (Ideal.Quotient.mk (Ideal.span (Set.range (relation P))))
    (MvPolynomial.rename_X (R := R) (Sigma.mk (β := fun i => MixedOrderedRootAlgebra.Index (P i).natDegree) i) v)

variable {B : Type*} [CommRing B] [Algebra R B]

/-- The universal map from a system of evaluations of all labelled frames. -/
def lift (f : ∀ i, Factor P i →ₐ[R] B) : Chart P →ₐ[R] B := by
  let x (v : CoordIndex P) := f v.1 (MixedOrderedRootAlgebra.coord (P v.1) _ v.2)
  let ev := MvPolynomial.aeval (R := R) x
  apply Ideal.Quotient.liftₐ _ ev
  change Ideal.span _ ≤ RingHom.ker ev.toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i, v⟩, rfl⟩
  change (MvPolynomial.aeval x) (MvPolynomial.rename (Sigma.mk i) _) = 0
  rw [MvPolynomial.aeval_rename]
  have he : MvPolynomial.aeval (x ∘ Sigma.mk i) =
      (f i).comp (Ideal.Quotient.mkₐ R (Ideal.span (Set.range (MixedOrderedRootAlgebra.relation (P i) _)))) :=
    MvPolynomial.algHom_ext (fun j => by simp [x, MixedOrderedRootAlgebra.coord])
  rw [he, AlgHom.comp_apply]
  have hz : Ideal.Quotient.mk _ (MixedOrderedRootAlgebra.relation (P i) _ v) = (0 : Factor P i) :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, rfl⟩)
  exact (congrArg (f i) hz).trans (map_zero _)

@[simp] theorem lift_coord (f : ∀ i, Factor P i →ₐ[R] B) (v : CoordIndex P) :
    lift P f (coord P v) = f v.1 (MixedOrderedRootAlgebra.coord (P v.1) _ v.2) :=
  MvPolynomial.aeval_X (R := R) (fun w : CoordIndex P => f w.1 (MixedOrderedRootAlgebra.coord (P w.1) _ w.2)) v

@[simp] theorem lift_comp_includeFactor (f : ∀ i, Factor P i →ₐ[R] B) (i : ι) :
    (lift P f).comp (includeFactor P i) = f i :=
  MixedOrderedRootAlgebra.point_ext fun j => by simp

theorem point_ext {f g : Chart P →ₐ[R] B}
    (h : ∀ i, f.comp (includeFactor P i) = g.comp (includeFactor P i)) : f = g := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range (relation P)))
  have e : f.comp q = g.comp q := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,v⟩
    simpa [q, coord] using DFunLike.congr_fun (h i) (MixedOrderedRootAlgebra.coord (P i) _ v)
  ext b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ b
  exact DFunLike.congr_fun e b

/-- Points over a commutative algebra are systems of points of the factor covers. -/
def pointsEquiv : (Chart P →ₐ[R] B) ≃ ∀ i, Factor P i →ₐ[R] B where
  toFun f i := f.comp (includeFactor P i)
  invFun := lift P
  left_inv _ := point_ext P (fun i => lift_comp_includeFactor _ _ i)
  right_inv f := funext (lift_comp_includeFactor P f)

variable {L : Type*} [Field L] [Algebra R L]

/-- Geometric points on the simultaneous chart are independent orderings of the labelled roots. -/
def pointsEquivFrames (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, ((P i).map (algebraMap R L)).Separable)
    (hsp : ∀ i, ((P i).map (algebraMap R L)).Splits) :
    (Chart P →ₐ[R] L) ≃ ∀ i, Fin (P i).natDegree ≃ (P i).rootSet L :=
  (pointsEquiv P).trans (Equiv.piCongrRight fun i => MixedOrderedRootAlgebra.pointsEquivFrames (hm i) (hs i) (hsp i))

@[simp] theorem pointsEquivFrames_apply (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, ((P i).map (algebraMap R L)).Separable)
    (hsp : ∀ i, ((P i).map (algebraMap R L)).Splits)
    (f : Chart P →ₐ[R] L) (i : ι) (j : Fin (P i).natDegree) :
    ((pointsEquivFrames P hm hs hsp f i j : (P i).rootSet L) : L) =
      f (coord P ⟨i, .inl j⟩) := by
  change f (includeFactor P i (MixedOrderedRootAlgebra.coord (P i) _ (.inl j))) = _
  simp

/-- The simultaneous chart is module-finite when all factors are monic and separable. -/
theorem chart_finite [Finite ι] (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable) :
    Module.Finite R (Chart P) := by
  let S := Algebra.adjoin R (Set.range (coord P))
  have : Module.Finite R S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (by
      rintro _ ⟨⟨i,v⟩,rfl⟩
      have : Module.Finite R (Factor P i) := MixedOrderedRootAlgebra.chart_finite (hm i) (hs i) _
      rw [← includeFactor_coord]
      exact IsIntegral.map (includeFactor P i) (IsIntegral.of_finite R _))
  apply Module.Finite.of_surjective S.val.toLinearMap
  rintro z
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ z
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range (relation P)))
  have hz : q F ∈ S := by
    induction F using MvPolynomial.induction_on with
    | C r => exact S.algebraMap_mem r
    | add _ _ hx hy => exact (map_add q _ _).symm ▸ S.add_mem hx hy
    | mul_X _ i h => exact (map_mul q _ _).symm ▸ S.mul_mem h (Algebra.subset_adjoin ⟨i,rfl⟩)
  exact ⟨⟨q F, hz⟩, rfl⟩

/-- Unique lifts across square-zero ideals are computed separately at each label. -/
theorem chart_etale [Finite ι] (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable) :
    Algebra.Etale R (Chart P) := by
  have : Algebra.FormallyEtale R (Chart P) := by
    apply Algebra.FormallyEtale.iff_comp_bijective.mpr
    intro A _ _ I hI
    let q := Ideal.Quotient.mkₐ R I
    have bij (i : ι) : Function.Bijective (fun f : Factor P i →ₐ[R] A => q.comp f) := by
      have : Algebra.Etale R (Factor P i) := MixedOrderedRootAlgebra.chart_etale (hm i) (hs i) _
      exact Algebra.FormallyEtale.comp_bijective R (Factor P i) I hI
    constructor
    · intro f g he
      apply point_ext
      intro i
      apply (bij i).injective
      exact congrArg (fun m => m.comp (includeFactor P i)) he
    · intro f
      choose h hh using fun i => (bij i).surjective (f.comp (includeFactor P i))
      refine ⟨lift P h, point_ext P (fun i => ?_)⟩
      change q.comp ((lift P h).comp (includeFactor P i)) = _
      rw [lift_comp_includeFactor]
      exact hh i
  exact ⟨inferInstance, inferInstance⟩

section JointField

open MixedOrderedRootAlgebra (frameComparison comp_eq_of_frameComparison etale_isField_of_factors)
variable {k : Type*} [Field k] [Fintype ι] (F : ι → k[X])
variable {E : Type*} [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]

/-- Full simultaneous root monodromy makes the labelled frame algebra a field. -/
theorem chart_isField_of_joint_action (hm : ∀ i, (F i).Monic) (hs : ∀ i, (F i).Separable)
    (hE : ∀ i, ((F i).map (algebraMap k E)).Splits)
    (hfull : Function.Surjective (fun (σ : E ≃ₐ[k] E) i =>
      MulAction.toPermHom (E ≃ₐ[k] E) ((F i).rootSet E) σ)) : IsField (Chart F) := by
  have : Algebra.Etale k (Chart F) := chart_etale F hm hs
  let Ω := AlgebraicClosure k
  let j : E →ₐ[k] Ω := IsAlgClosed.lift
  let f (i : ι) : Factor F i →ₐ[k] E :=
    (MixedOrderedRootAlgebra.pointsEquivFrames (hm i) (hs i).map (hE i)).symm
      (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree (hs i) (hE i))).symm
  apply etale_isField_of_factors (Ω := Ω) (lift F f)
  intro g
  have hΩ (i : ι) : ((F i).map (algebraMap k Ω)).Splits := IsAlgClosed.splits _
  let t (i : ι) := g.comp (includeFactor F i)
  obtain ⟨σ, hσ⟩ := hfull fun i => frameComparison (hm i) (hs i) (hE i) (hΩ i) j (f i) (t i)
  refine ⟨j.comp σ.toAlgHom, point_ext F fun i => ?_⟩
  rw [AlgHom.comp_assoc, lift_comp_includeFactor]
  exact (comp_eq_of_frameComparison (hm i) (hs i) (hE i) (hΩ i) j (f i) (t i) σ
    (congrFun hσ i)).symm

/-- The splitting field of the product suffices for the simultaneous frame criterion. -/
theorem chart_isField_of_joint_splitting_action (hm : ∀ i, (F i).Monic)
    (hs : ∀ i, (F i).Separable)
    (hfull : let K := (∏ i, F i).SplittingField
      Function.Surjective (fun (σ : K ≃ₐ[k] K) i =>
        MulAction.toPermHom (K ≃ₐ[k] K) ((F i).rootSet K) σ)) : IsField (Chart F) := by
  apply chart_isField_of_joint_action F hm hs (E := (∏ i, F i).SplittingField) _ hfull
  intro i
  have hn : ∏ i, F i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne_zero
  exact (SplittingField.splits (∏ i, F i)).of_dvd (map_ne_zero hn)
    ((map_dvd_map' _).mpr (Finset.dvd_prod_of_mem F (Finset.mem_univ i)))

end JointField

end HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra
