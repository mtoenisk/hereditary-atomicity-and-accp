import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The affine chart of ordered distinct roots

For a polynomial over a parameter ring, the coordinates are its ordered roots
and the inverses of their pairwise differences. At a split separable monic
specialization, evaluation identifies its field-valued points with all frames
of the specialized root set.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra

open Polynomial

variable {R : Type*} [CommRing R]

/-- The ordered pairs of distinct root indices. -/
abbrev Pair (d : ℕ) := {a : Fin d × Fin d // a.1 ≠ a.2}

/-- Root coordinates and inverse-difference coordinates. -/
abbrev Index (d : ℕ) := Fin d ⊕ Pair d

/-- Root equations and inverse-difference equations in affine space. -/
def relation (P : R[X]) (d : ℕ) : Index d → MvPolynomial (Index d) R
  | .inl i => aeval (MvPolynomial.X (.inl i)) P
  | .inr a => (MvPolynomial.X (.inl a.val.1) - MvPolynomial.X (.inl a.val.2)) *
      MvPolynomial.X (.inr a) - 1

/-- The coordinate algebra of the open ordered-root chart. -/
abbrev Chart (P : R[X]) (d : ℕ) :=
  MvPolynomial (Index d) R ⧸ Ideal.span (Set.range (relation P d))

instance chartFinitePresentation (P : R[X]) (d : ℕ) :
    Algebra.FinitePresentation R (Chart P d) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

/-- An affine coordinate on the chart. -/
def coord (P : R[X]) (d : ℕ) (v : Index d) : Chart P d :=
  Ideal.Quotient.mk _ (MvPolynomial.X v)

private theorem relation_zero (P : R[X]) (d : ℕ) (v : Index d) :
    Ideal.Quotient.mk _ (relation P d v) = (0 : Chart P d) :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, rfl⟩)

theorem aeval_root (P : R[X]) {d : ℕ} (i : Fin d) :
    aeval (coord P d (.inl i)) P = 0 := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range (relation P d)))
  have h := relation_zero P d (.inl i)
  change q (aeval (MvPolynomial.X (.inl i)) P) = 0 at h
  exact (aeval_algHom_apply q _ _).trans h

theorem difference_mul_inv (P : R[X]) {d : ℕ} (a : Pair d) :
    (coord P d (.inl a.val.1) - coord P d (.inl a.val.2)) *
      coord P d (.inr a) = 1 := by
  have h := relation_zero P d (.inr a)
  change Ideal.Quotient.mk _ ((_ - _) * _ - 1) = (0 : Chart P d) at h
  simpa only [map_sub, sub_eq_zero, map_mul, map_one, coord] using h

variable {L : Type*} [Field L] [Algebra R L] {P : R[X]} {d : ℕ}

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The universal map for a root tuple whose pairwise differences are units. -/
def liftUnits (x : Fin d → A) (hr : ∀ i, aeval (x i) P = 0)
    (hu : ∀ a : Pair d, IsUnit (x a.val.1 - x a.val.2)) : Chart P d →ₐ[R] A := by
  let vals : Index d → A := Sum.elim x (fun a => ↑(hu a).unit⁻¹)
  let ev := MvPolynomial.aeval (R := R) vals
  apply Ideal.Quotient.liftₐ _ ev
  change Ideal.span _ ≤ RingHom.ker ev.toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i | a, rfl⟩
  · change ev (aeval (MvPolynomial.X (.inl i)) P) = 0
    simp [ev, ← aeval_algHom_apply, vals, hr]
  · change ev ((_ - _) * _ - 1) = 0
    simp [ev, vals]

@[simp] theorem liftUnits_root (x : Fin d → A) (hr : ∀ i, aeval (x i) P = 0)
    (hu : ∀ a : Pair d, IsUnit (x a.val.1 - x a.val.2)) (i : Fin d) :
    liftUnits x hr hu (coord P d (.inl i)) = x i := by
  exact MvPolynomial.aeval_X (R := R) (Sum.elim x
    (fun a : Pair d => (↑(hu a).unit⁻¹ : A))) (.inl i)

/-- An ordered collection of distinct roots gives a field-valued point. -/
def lift (x : Fin d → L) (hr : ∀ i, aeval (x i) P = 0) (hi : Function.Injective x) :
    Chart P d →ₐ[R] L :=
  liftUnits x hr (fun a => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hi.ne a.property)))

@[simp] theorem lift_root (x : Fin d → L) (hr : ∀ i, aeval (x i) P = 0)
    (hi : Function.Injective x) (i : Fin d) :
    lift x hr hi (coord P d (.inl i)) = x i :=
  liftUnits_root _ _ _ _

private theorem point_difference (f : Chart P d →ₐ[R] A) (a : Pair d) :
    (f (coord P d (.inl a.val.1)) - f (coord P d (.inl a.val.2))) *
      f (coord P d (.inr a)) = 1 := by
  simpa using congrArg f (difference_mul_inv P a)

/-- The root coordinates determine every map from the chart. -/
theorem point_ext {f g : Chart P d →ₐ[R] A}
    (h : ∀ i, f (coord P d (.inl i)) = g (coord P d (.inl i))) : f = g := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range (relation P d)))
  have he : f.comp q = g.comp q := by
    apply MvPolynomial.algHom_ext
    rintro (i | a)
    · exact h i
    · change f (coord P d (.inr a)) = g (coord P d (.inr a))
      have hf := point_difference f a
      have hg := point_difference g a
      rw [h, h] at hf
      exact inv_unique hf hg
  ext z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ z
  exact DFunLike.congr_fun he z

theorem point_injective (f : Chart P d →ₐ[R] L) :
    Function.Injective (fun i => f (coord P d (.inl i))) := by
  intro i j h
  by_contra hij
  have hu := point_difference f ⟨(i, j), hij⟩
  change (f (coord P d (.inl i)) - f (coord P d (.inl j))) * _ = 1 at hu
  simp [h] at hu

private def pairMap (σ : Equiv.Perm (Fin d)) (a : Pair d) : Pair d :=
  ⟨(σ a.val.1, σ a.val.2), σ.injective.ne a.property⟩

private def relabelHom (P : R[X]) (σ : Equiv.Perm (Fin d)) : Chart P d →ₐ[R] Chart P d :=
  liftUnits (fun i => coord P d (.inl (σ i))) (fun i => aeval_root P (σ i))
    (fun a => IsUnit.of_mul_eq_one _ (difference_mul_inv P (pairMap σ a)))

private theorem relabelHom_root (P : R[X]) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    relabelHom P σ (coord P d (.inl i)) = coord P d (.inl (σ i)) :=
  liftUnits_root _ _ _ _

/-- The coordinate-algebra automorphism permuting the numbered roots. -/
def relabel (P : R[X]) (σ : Equiv.Perm (Fin d)) : Chart P d ≃ₐ[R] Chart P d :=
  AlgEquiv.ofAlgHom (relabelHom P σ) (relabelHom P σ.symm)
    (point_ext (fun i => by simp [relabelHom_root]))
    (point_ext (fun i => by simp [relabelHom_root]))

@[simp] theorem relabel_root (P : R[X]) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    relabel P σ (coord P d (.inl i)) = coord P d (.inl (σ i)) :=
  relabelHom_root P σ i

/-- Relabelling gives a symmetric-group action by parameter-algebra automorphisms. -/
def relabelAction (P : R[X]) (d : ℕ) : Equiv.Perm (Fin d) →* (Chart P d ≃ₐ[R] Chart P d) where
  toFun := relabel P
  map_one' := AlgEquiv.coe_toAlgHom_injective (point_ext (fun i => by simp))
  map_mul' σ τ := AlgEquiv.coe_toAlgHom_injective (point_ext (fun i => by
    simp [AlgEquiv.mul_apply, Equiv.Perm.mul_apply]))

/-- A period of the permutation is a period of the deck transformation. -/
theorem relabel_pow_eq_one (P : R[X]) (σ : Equiv.Perm (Fin d)) {m : ℕ} (h : σ ^ m = 1) :
    relabel P σ ^ m = 1 := by
  change (relabelAction P d) σ ^ m = 1
  rw [← map_pow, h, map_one]

/-- Twisted equivariance on the whole algebra is detected on the root coordinates. -/
theorem twisted_iff_roots (f : Chart P d →ₐ[R] A) (σ : Equiv.Perm (Fin d)) (φ : A →ₐ[R] A) :
    (∀ b, f (relabel P σ b) = φ (f b)) ↔
      ∀ i, f (coord P d (.inl (σ i))) = φ (f (coord P d (.inl i))) := by
  constructor
  · intro h i
    simpa using h (coord P d (.inl i))
  · intro h
    have he : f.comp (relabel P σ).toAlgHom = φ.comp f := by
      apply point_ext
      intro i
      simpa using h i
    exact DFunLike.congr_fun he

/-- The affine twisted Frobenius equation is equivalent to the coordinatewise power equations. -/
theorem twisted_pow_iff_roots (f : Chart P d →ₐ[R] A) (σ : Equiv.Perm (Fin d))
    (φ : A →ₐ[R] A) (q : ℕ) (hφ : ∀ x, φ x = x ^ q) :
    (∀ b, f (relabel P σ b) = (f b) ^ q) ↔
      ∀ i, f (coord P d (.inl (σ i))) = (f (coord P d (.inl i))) ^ q := by
  simpa only [hφ] using twisted_iff_roots f σ φ

/-- For points with varying parameters, twisted equivariance amounts to fixed
parameter values together with twisted root coordinates. -/
theorem twisted_ringHom_iff_roots {S : Type*} [CommRing S] (f : Chart P d →+* S)
    (σ : Equiv.Perm (Fin d)) (φ : S →+* S) :
    (∀ b, f (relabel P σ b) = φ (f b)) ↔
      (∀ r : R, φ (f (algebraMap R (Chart P d) r)) = f (algebraMap R (Chart P d) r)) ∧
      ∀ i, f (coord P d (.inl (σ i))) = φ (f (coord P d (.inl i))) := by
  constructor
  · intro h
    exact ⟨fun r => by simpa using (h (algebraMap R (Chart P d) r)).symm,
      fun i => by simpa using h (coord P d (.inl i))⟩
  · rintro ⟨hbase, hroot⟩
    let : Algebra R S := (f.comp (algebraMap R (Chart P d))).toAlgebra
    let F : Chart P d →ₐ[R] S := { f with commutes' := fun _ => rfl }
    let Φ : S →ₐ[R] S := { φ with commutes' := hbase }
    exact (twisted_iff_roots F σ Φ).mpr hroot

private theorem card_roots (hm : P.Monic) (hs : (P.map (algebraMap R L)).Separable)
    (hsp : (P.map (algebraMap R L)).Splits) :
    Fintype.card (P.rootSet L) = P.natDegree := by
  classical
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [aroots_def,
    Multiset.toFinset_card_of_nodup (nodup_roots hs), ← hsp.natDegree_eq_card_roots,
    hm.natDegree_map]

/-- Over a split separable specialization of a monic polynomial, points of the
ordered-root chart are precisely bijective numberings of its roots. -/
def pointsEquivFrames (hm : P.Monic) (hs : (P.map (algebraMap R L)).Separable)
    (hsp : (P.map (algebraMap R L)).Splits) :
    (Chart P P.natDegree →ₐ[R] L) ≃ (Fin P.natDegree ≃ P.rootSet L) where
  toFun f := by
    let x (i : Fin P.natDegree) : P.rootSet L :=
      ⟨f (coord P _ (.inl i)), hm.mem_rootSet.mpr <| by
        rw [aeval_algHom_apply, aeval_root, map_zero]⟩
    apply Equiv.ofBijective x
    apply (Fintype.bijective_iff_injective_and_card x).mpr
    exact ⟨fun _ _ h => point_injective f (congrArg Subtype.val h),
      (Fintype.card_fin _).trans (card_roots hm hs hsp).symm⟩
  invFun e := lift (fun i => (e i : L))
    (fun i => aeval_eq_zero_of_mem_rootSet (e i).property)
    (Subtype.val_injective.comp e.injective)
  left_inv f := point_ext fun i => by simp
  right_inv e := Equiv.ext fun i => Subtype.ext (lift_root _ _ _ i)

@[simp] theorem pointsEquivFrames_apply (hm : P.Monic) (hs : (P.map (algebraMap R L)).Separable)
    (hsp : (P.map (algebraMap R L)).Splits) (f : Chart P P.natDegree →ₐ[R] L)
    (i : Fin P.natDegree) :
    ((pointsEquivFrames hm hs hsp f i : P.rootSet L) : L) = f (coord P _ (.inl i)) := rfl

/-- Precomposing an affine point with a relabelling permutes its frame entries. -/
theorem pointsEquivFrames_relabel (hm : P.Monic) (hs : (P.map (algebraMap R L)).Separable)
    (hsp : (P.map (algebraMap R L)).Splits) (f : Chart P P.natDegree →ₐ[R] L)
    (σ : Equiv.Perm (Fin P.natDegree)) :
    pointsEquivFrames hm hs hsp (f.comp (relabel P σ).toAlgHom) =
      σ.trans (pointsEquivFrames hm hs hsp f) := by
  ext i
  simp

/-- Acting on a point by a scalar-field automorphism acts on every entry of its frame. -/
theorem pointsEquivFrames_comp (hm : P.Monic) (hs : (P.map (algebraMap R L)).Separable)
    (hsp : (P.map (algebraMap R L)).Splits) (f : Chart P P.natDegree →ₐ[R] L)
    (σ : L ≃ₐ[R] L) (i : Fin P.natDegree) :
    ((pointsEquivFrames hm hs hsp (σ.toAlgHom.comp f) i : P.rootSet L) : L) =
      σ (pointsEquivFrames hm hs hsp f i : L) := rfl

end HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra
