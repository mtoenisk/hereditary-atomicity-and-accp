import HereditaryAtomicity.PrimeCounterexample.RadicialPoints
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Geometric separation over a finite-type subalgebra

A ring integral over a finite-type algebra over a field is Jacobson even when the
integral extension is infinite. Every closed point admits geometric points in
any algebraically closed extension of the ground field. Applied to the tensor
square, this converts separation of geometric points by blocks into universal
injectivity.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w

/-- Detect a nilpotent using one algebraically closed field when the ring
is integral, possibly infinitely so, over a finite-type algebra. -/
theorem isNilpotent_of_geometric_vanishing_of_integral
    (k A Ω : Type*) [Field k] [CommRing A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k A] [Algebra.FiniteType k A]
    {T : Type*} [CommRing T] [Algebra A T] [Algebra.IsIntegral A T] (z : T)
    (h : ∀ f : T →+* Ω, f z = 0) : IsNilpotent z := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have : IsJacobsonRing T := isJacobsonRing_of_isIntegral (R := A)
  change z ∈ (⊥ : Ideal T).radical
  rw [Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro P ⟨_, hP⟩
  let : P.IsMaximal := hP
  let Q := P.under A
  let : Q.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  let : Field (A ⧸ Q) := Ideal.Quotient.field Q
  let : Field (T ⧸ P) := Ideal.Quotient.field P
  let : Module.Finite k (A ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k _
  let j : (A ⧸ Q) →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra (A ⧸ Q) Ω := j.toRingHom.toAlgebra
  let i : (T ⧸ P) →ₐ[A ⧸ Q] Ω := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply i.injective
  exact (h (i.toRingHom.comp (Ideal.Quotient.mk P))).trans (map_zero i).symm

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- Suppose the two rings of an inclusion are algebras over a finite-type
anchor, and the upper ring is integral over the anchor. Agreement at geometric
points on one element forces its diagonal difference to be nilpotent. -/
theorem isNilpotent_diagonal_of_geometric_points_of_integral
    (k A Ω : Type*) [Field k] [CommRing A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra A R] [Algebra A B]
    [IsScalarTower A R B] [Algebra.IsIntegral A B] (b : B)
    (h : ∀ f g : B →+* Ω, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    IsNilpotent (Algebra.TensorProduct.includeLeftSubRight R B b) := by
  let T := B ⊗[R] B
  let l : B →+* T := Algebra.TensorProduct.includeLeftRingHom
  let r : B →+* T := Algebra.TensorProduct.includeRight.toRingHom
  let : Algebra.IsIntegral R B := Algebra.IsIntegral.tower_top A
  let : Algebra.IsIntegral A T := Algebra.IsIntegral.trans B
  apply isNilpotent_of_geometric_vanishing_of_integral k A Ω (T := T)
  intro q
  have hbase : l.comp (algebraMap R B) = r.comp (algebraMap R B) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  change q (l b - r b) = 0
  rw [map_sub, sub_eq_zero]
  exact h (q.comp l) (q.comp r) (congrArg (RingHom.comp q) hbase)

/-- Geometric points in a single algebraically closed extension test universal
injectivity for an integral tower over a finite-type anchor. -/
theorem universallyInjective_of_geometric_points_of_integral
    (k A Ω : Type*) [Field k] [CommRing A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra A R] [Algebra A B]
    [IsScalarTower A R B] [Algebra.IsIntegral A B]
    (h : ∀ f g : B →+* Ω, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f = g) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  apply (universallyInjective_spec_iff_field_points _).mpr
  intro K _ f g hbase
  ext b
  apply field_points_agree_of_nilpotent_diagonal b _ f g hbase
  exact isNilpotent_diagonal_of_geometric_points_of_integral k A Ω b
    (fun φ ψ heq => RingHom.congr_fun (h φ ψ heq) b)

end HereditaryAtomicity.PrimeCounterexample
