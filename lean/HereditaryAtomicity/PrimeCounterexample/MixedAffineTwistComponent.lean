import HereditaryAtomicity.PrimeCounterexample.MixedAffineTwistPoints
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Descent of a stable labelled component

The desired ordering of residue labels can cut out a component only after
extending constants. A Galois-stable ideal descends as an affine algebra
with precisely those twisted points on which the ideal vanishes.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable {K E A : Type*} [Field K] [Field E] [Algebra K E] [CommRing A]
  [Algebra K A] [Algebra E A] [IsScalarTower K E A] (ρ : Action K E A)
  (J : Ideal A) (hJ : ∀ σ, J.map (ρ.act σ).toRingHom = J)

/-- Descend the action itself through the ideal of the labelled component. -/
def quotientAction : Action K E (A ⧸ J) where
  act := {
    toFun := fun σ => Ideal.quotientEquivAlg J J (ρ.act σ) (hJ σ).symm
    map_one' := by
      ext a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp
    map_mul' := fun σ η => by
      ext a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact congrArg (Ideal.Quotient.mk J) (DFunLike.congr_fun (map_mul ρ.act σ η) x) }
  onConstants := fun σ t => by
    exact congrArg (Ideal.Quotient.mk J) (ρ.onConstants σ t)

variable [FiniteDimensional K E] [IsGalois K E]

/-- Equivariant points on the component are the equivariant points of the
ambient chart at which the defining ideal vanishes. -/
def quotientEquivariantPoints : EquivariantPoint (quotientAction ρ J hJ) ≃
    {f : EquivariantPoint ρ // ∀ a ∈ J, f.val a = 0} where
  toFun f :=
    ⟨⟨f.val.comp (Ideal.Quotient.mkₐ E J), fun σ a => f.property σ (Ideal.Quotient.mk J a)⟩,
      fun a ha => by
        change f.val (Ideal.Quotient.mk J a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
  invFun p :=
    ⟨Ideal.Quotient.liftₐ J p.val.val p.property, fun σ z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact p.val.property σ a⟩
  left_inv f := by
    apply Subtype.ext
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    rfl

/-- Rational points of the descended component, without requiring the
component ideal to be defined over the ground field. -/
def componentPointsEquiv : (fixed (quotientAction ρ J hJ) →ₐ[K] K) ≃
    {f : EquivariantPoint ρ // ∀ a ∈ J, f.val a = 0} :=
  (pointsEquiv (quotientAction ρ J hJ)).trans (quotientEquivariantPoints ρ J hJ)

open Polynomial

variable {I : Type*}

/-- Each numbered root must belong to its prescribed conjugate factor. -/
def labelIdeal (x : I → A) (Q : I → A[X]) : Ideal A :=
  Ideal.span (Set.range fun i => (Q i).eval (x i))

/-- Permuting the numbered roots and their conjugate factors together
preserves the labelled locus. -/
theorem map_labelIdeal (u : A ≃ₐ[K] A) (x : I → A) (Q : I → A[X]) (s : Equiv.Perm I)
    (hx : ∀ i, u (x i) = x (s i)) (hQ : ∀ i, (Q i).map u.toRingHom = Q (s i)) :
    (labelIdeal x Q).map u.toRingHom = labelIdeal x Q := by
  rw [labelIdeal, Ideal.map_span]
  congr 1
  rw [← Set.range_comp']
  have he (i : I) : u ((Q i).eval (x i)) = (Q (s i)).eval (x (s i)) := by
    rw [← hx, ← hQ]
    exact (Polynomial.eval_map_apply (p := Q i) u.toRingHom (x i)).symm
  change Set.range (fun i => u ((Q i).eval (x i))) = _
  simp_rw [he]
  exact s.surjective.range_comp (fun i => (Q i).eval (x i))

/-- The vanishing condition on the component is checked on individual
root-factor equations. -/
theorem vanishes_labelIdeal_iff (f : A →ₐ[E] E) (x : I → A) (Q : I → A[X]) :
    (∀ a ∈ labelIdeal x Q, f a = 0) ↔ ∀ i, ((Q i).map f.toRingHom).eval (f (x i)) = 0 := by
  have he (i : I) : ((Q i).map f.toRingHom).eval (f (x i)) = f ((Q i).eval (x i)) :=
    Polynomial.eval_map_apply (p := Q i) f.toRingHom (x i)
  simp_rw [he]
  change labelIdeal x Q ≤ RingHom.ker f.toRingHom ↔ _
  rw [labelIdeal, Ideal.span_le]
  exact ⟨fun h i => h ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
