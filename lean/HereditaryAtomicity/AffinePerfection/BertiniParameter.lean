import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic

/-!
# Rational specialization and tensor products over algebraically closed fields

Nonempty principal opens on an integral affine parameter chart of finite type admit
rational parameters. Applied to the coefficients of two tensors in a vector-space
basis, this gives a direct proof that the tensor product of any two domains over an
algebraically closed field is a domain. The latter applies to pairs of generic points
of the variety in the affine slicing lemma.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A]

/-- A nonempty principal open in an integral affine variety over an algebraically closed
field contains a rational point. -/
theorem exists_rationalPoint_principalOpen (f : A) (hf : f ≠ 0) :
    ∃ x : A →ₐ[k] k, x f ≠ 0 := by
  classical
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hsep : ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m := by
    by_contra! h
    apply hf
    have hm : f ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mem_sInf.mpr fun m hm ↦ h m hm.2
    rwa [isJacobsonRing_iff_prime_eq.mp inferInstance ⊥ Ideal.isPrime_bot] at hm
  obtain ⟨m, hm, hfm⟩ := hsep
  let := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let ι : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨ι.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  intro h
  apply hfm
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (ι.injective (h.trans (map_zero ι).symm))

/-- One geometric parameter over the original algebraically closed field satisfies all
members of any finite family of nonempty principal open conditions. -/
theorem exists_rationalPoint_finite_principalOpen {ι : Type*} (s : Finset ι)
    (f : ι → A) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ x : A →ₐ[k] k, ∀ i ∈ s, x (f i) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_rationalPoint_principalOpen (k := k)
    (∏ i ∈ s, f i) (Finset.prod_ne_zero_iff.mpr hf)
  rw [map_prod] at hx
  exact ⟨x, Finset.prod_ne_zero_iff.mp hx⟩

open scoped TensorProduct

/-- Products of integral affine varieties over an algebraically closed field are integral.
Only the first factor needs to be finite type in this direct specialization proof. -/
theorem isDomain_tensorProduct_of_isAlgClosed_finiteType
    (B : Type*) [CommRing B] [IsDomain B] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k B
  let c := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have hcoord (z : A ⊗[k] B) (hz : z ≠ 0) : ∃ i, c z i ≠ 0 := by
    by_contra! h
    apply hz
    apply c.injective
    ext i
    simpa using h i
  let ev (f : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
    Algebra.TensorProduct.productMap ((Algebra.ofId k B).comp f) (AlgHom.id k B)
  have heval (f : A →ₐ[k] k) (i) (z : A ⊗[k] B) : b.repr (ev f z) i = f (c z i) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp [hz, hw]
    | tmul a t =>
      change b.repr (ev f (a ⊗ₜ[k] t)) i = f (TensorProduct.equivFinsuppOfBasisRight b _ i)
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      change b.repr (algebraMap k B (f a) * t) i = f (b.repr t i • a)
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, map_smul]
      exact mul_comm _ _
  obtain ⟨f₀, _⟩ := exists_rationalPoint_principalOpen (k := k) (1 : A) one_ne_zero
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨?_, (ev f₀).toRingHom.domain_nontrivial⟩
  constructor
  intro z w h
  by_contra! hn
  obtain ⟨i, hi⟩ := hcoord z hn.1
  obtain ⟨j, hj⟩ := hcoord w hn.2
  obtain ⟨f, hf⟩ := exists_rationalPoint_principalOpen (k := k) _ (mul_ne_zero hi hj)
  rw [map_mul, mul_ne_zero_iff] at hf
  have h0 := congrArg (ev f) h
  rw [map_mul, map_zero, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact hf.1 (by simpa [h0] using (heval f i z).symm)
  · exact hf.2 (by simpa [h0] using (heval f j w).symm)

/-- Over an algebraically closed field, the tensor product of two arbitrary domains is
a domain. Both function fields on the incidence-pair chart can be used directly. -/
theorem isDomain_tensorProduct_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k]
    (A B : Type*) [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] : IsDomain (A ⊗[k] B) := by
  classical
  have hnt := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k A B
    (algebraMap k B).injective
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨?_, hnt⟩
  constructor
  intro x y h
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset y
  let u := (s ∪ t).image Prod.snd
  let D := Algebra.adjoin k (u : Set B)
  have : Algebra.FiniteType k D := D.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset u)
  have : IsDomain (D ⊗[k] A) := isDomain_tensorProduct_of_isAlgClosed_finiteType A
  let e := Algebra.TensorProduct.comm k A D
  have : IsDomain (A ⊗[k] D) := e.injective.isDomain _
  let f : A ⊗[k] D →ₐ[A] A ⊗[k] B := Algebra.TensorProduct.map (AlgHom.id A A) D.val
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hin (v : Finset (A × B)) (hv : v ⊆ s ∪ t) :
      (∑ i ∈ v, i.1 ⊗ₜ[k] i.2) ∈ D.baseChange A := by
    exact Subalgebra.sum_mem _ fun i hi ↦
      Subalgebra.tmul_mem_baseChange (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (hv hi))) _
  obtain ⟨x', hx⟩ := hs ▸ hin s Finset.subset_union_left
  obtain ⟨y', hy⟩ := ht ▸ hin t Finset.subset_union_right
  change f x' = x at hx
  change f y' = y at hy
  rw [← hx, ← hy, ← map_mul, ← map_zero f, hf.eq_iff, mul_eq_zero] at h
  rcases h with h | h
  · left
    simp [← hx, h]
  · right
    simp [← hy, h]

end HereditaryAtomicity.AffinePerfection
