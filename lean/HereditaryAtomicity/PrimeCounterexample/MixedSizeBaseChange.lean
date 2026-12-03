import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Size under arbitrary extension of the constant field

On a finite free stage the multiplication matrix of an old element base
changes entry by entry. Both its polynomial norm degree and the generic rank
are consequently unchanged, including for the infinite final constant field.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSizeBaseChange

open MixedDivisorDegree MixedPrincipalSize
open scoped TensorProduct

attribute [local instance] FractionRing.liftAlgebra MvPolynomial.algebraMvPolynomial

/-- Computing the relative norm commutes with any scalar extension of a
finite free algebra. -/
theorem norm_tensor {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra R S] [Module.Free R A] [Module.Finite R A] (a : A) :
    Algebra.norm S (1 ⊗ₜ[R] a : S ⊗[R] A) = algebraMap R S (Algebra.norm R a) := by
  classical
  let b := Module.Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det (b.baseChange S), Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def]

variable {ι k l A C : Type*} [Field k] [Field l] [Algebra k l]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    [Algebra (Seed ι k) A] [Module.Free (Seed ι k) A] [Module.Finite (Seed ι k) A]
    [FaithfulSMul (Seed ι k) A] [Algebra (Seed ι l) C] [Module.Free (Seed ι l) C]
    [Module.Finite (Seed ι l) C] [FaithfulSMul (Seed ι l) C]

local notation "S" => Seed ι k
local notation "T" => Seed ι l

/-- The geometric image of an old function has exactly its arithmetic
normalized size. The tensor presentation may use any constant extension. -/
theorem size_tensor (e : T ⊗[S] A ≃ₐ[T] C) (a : A) :
    size (ι := ι) (k := l) C (e (1 ⊗ₜ[S] a)) = size (ι := ι) (k := k) A a := by
  have hrank : Module.finrank (FractionRing T) (FractionRing C) =
      Module.finrank (FractionRing S) (FractionRing A) := by
    rw [IsFractionRing.finrank_eq T (FractionRing T) C (FractionRing C),
      IsFractionRing.finrank_eq S (FractionRing S) A (FractionRing A),
      ← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  unfold size
  rw [hrank, Algebra.intNorm_eq_norm, Algebra.intNorm_eq_norm,
    Algebra.norm_eq_of_algEquiv, norm_tensor, MvPolynomial.algebraMap_def]
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ (algebraMap k l).injective]

/-- A constant-field equivalence that fixes old functions respects the whole
larger polynomial seed as soon as it respects the coordinate variables. -/
def over_polynomial_seed [Algebra l C] [IsScalarTower l T C]
    (e : T ⊗[S] A ≃ₐ[l] C) (i : A →+* C)
    (hold : ∀ a, e (1 ⊗ₜ[S] a) = i a)
    (hx : ∀ j : ι, i (algebraMap S A (MvPolynomial.X j)) = algebraMap T C (MvPolynomial.X j)) :
    T ⊗[S] A ≃ₐ[T] C := by
  refine { e.toRingEquiv with commutes' := ?_ }
  have h : e.toRingHom.comp (algebraMap T (T ⊗[S] A)) = algebraMap T C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change e (algebraMap T (T ⊗[S] A) (algebraMap l T c)) = algebraMap T C (algebraMap l T c)
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, e.commutes]
    · intro j
      have hX : algebraMap S T (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
      change e (algebraMap T (T ⊗[S] A) (MvPolynomial.X j)) = _
      rw [← hX, ← IsScalarTower.algebraMap_apply S T (T ⊗[S] A)]
      calc
        _ = e (1 ⊗ₜ[S] algebraMap S A (MvPolynomial.X j)) := by
          congr 1
          exact (Algebra.TensorProduct.includeRight (R := S) (A := T) (B := A)).commutes _ |>.symm
        _ = _ := ((hold _).trans (hx j)).trans (congrArg (algebraMap T C) hX.symm)
  intro s
  exact RingHom.congr_fun h s

end HereditaryAtomicity.PrimeCounterexample.MixedSizeBaseChange
