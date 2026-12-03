import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels
import Mathlib.FieldTheory.Finite.Extension

/-! # A common finite field for every parameter and residue orbit

The splitting polynomial contains both the nonzero specializations and the
finite-field equations for the residue fields. In its splitting field, all
coordinates of all labelled geometric frames can be compared directly.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonSplittingField

open Polynomial
open scoped Polynomial

noncomputable section

variable {F C I : Type*} [Field F] [Fintype C] [Fintype I]
  (L : I → Type*) (P : C → I → F[X])

open Classical in
private def nonzeroPart (f : F[X]) : F[X] := if f = 0 then 1 else f

/-- A single polynomial whose splitting field contains all the requested roots and constants. -/
def commonPolynomial : F[X] :=
  (∏ i, (X ^ Nat.card (L i) - X)) * ∏ c, ∏ i, nonzeroPart (P c i)

/-- A finite-dimensional extension of the base, in the universe of the base field. -/
abbrev CommonField := (commonPolynomial L P).SplittingField

variable [Finite F] [∀ i, Field (L i)] [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]

private theorem commonPolynomial_ne_zero : commonPolynomial L P ≠ 0 := by
  classical
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have : Finite (L i) := Module.finite_of_finite F
    exact FiniteField.X_pow_card_sub_X_ne_zero _ (Finite.one_lt_card (α := L i))
  · apply Finset.prod_ne_zero_iff.mpr
    intro c _
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases h : P c i = 0 <;> simp [nonzeroPart, h]

private theorem splits_of_dvd {f : F[X]} (h : f ∣ commonPolynomial L P) :
    (f.map (algebraMap F (CommonField L P))).Splits :=
  (SplittingField.splits (commonPolynomial L P)).of_dvd (map_ne_zero (commonPolynomial_ne_zero L P))
    (Polynomial.map_dvd _ h)

/-- Every specialization splits in the same field, including zero specializations. -/
theorem splits_specialization (c : C) (i : I) :
    ((P c i).map (algebraMap F (CommonField L P))).Splits := by
  classical
  by_cases hz : P c i = 0
  · simp [hz]
  apply splits_of_dvd L P
  have hi := Finset.dvd_prod_of_mem (fun j => nonzeroPart (P c j)) (Finset.mem_univ i)
  rw [nonzeroPart, ite_eq_right hz] at hi
  exact hi.trans ((Finset.dvd_prod_of_mem (fun b => ∏ j, nonzeroPart (P b j))
    (Finset.mem_univ c)).trans (dvd_mul_left _ _))

/-- The finite-field equation for every residue field splits in the common field. -/
theorem splits_residue_equation (i : I) :
    ((X ^ Nat.card (L i) - X : F[X]).map (algebraMap F (CommonField L P))).Splits := by
  apply splits_of_dvd L P
  exact (Finset.dvd_prod_of_mem (fun j => (X ^ Nat.card (L j) - X : F[X]))
    (Finset.mem_univ i)).trans (dvd_mul_right _ _)

/-- Compatible with F because each residue field is the splitting field of its
own finite-field equation over F. -/
def residueEmbedding (i : I) : L i →ₐ[F] CommonField L P := by
  letI : Finite (L i) := Module.finite_of_finite F
  letI : Fintype (L i) := Fintype.ofFinite _
  apply IsSplittingField.lift (L i) (X ^ Fintype.card (L i) - X)
  rw [Fintype.card_eq_nat_card]
  exact splits_residue_equation L P i

/-- Scalar structure on the common field for a particular residue index. -/
abbrev residueAlgebra (i : I) : Algebra (L i) (CommonField L P) :=
  (residueEmbedding L P i).toRingHom.toAlgebra

theorem residueTower (i : I) :
    letI := residueAlgebra L P i
    IsScalarTower F (L i) (CommonField L P) :=
  IsScalarTower.of_algHom (residueEmbedding L P i)

/-- All conjugate geometric factors of a nonzero orbit specialization split
after using the same embedding of its residue field. -/
theorem splits_conjugate_factor (c : C) (i : I) (Q : (L i)[X])
    (h : MixedOrbitRootLabels.IsOrbitProduct (P c i) Q) (hn : P c i ≠ 0) (σ : L i ≃ₐ[F] L i) :
    ((Q.map σ.toRingHom).map (residueEmbedding L P i).toRingHom).Splits := by
  have hf : Q.map σ.toRingHom ∣ (P c i).map (algebraMap F (L i)) := by
    rw [h]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)
  have hdvd := Polynomial.map_dvd (residueEmbedding L P i).toRingHom hf
  have hcomp : (residueEmbedding L P i).toRingHom.comp (algebraMap F (L i)) =
      algebraMap F (CommonField L P) := RingHom.ext fun x => (residueEmbedding L P i).commutes x
  rw [map_map _ _ (P c i), hcomp] at hdvd
  exact (splits_specialization L P c i).of_dvd (map_ne_zero hn) hdvd

/-- Fix the field of constants before choosing any parameter or fibre. The
degree can be made a multiple of a prescribed deck order and all residue
degrees simultaneously. -/
theorem exists_fixed_constants (M : ℕ) (hM : 0 < M) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E),
      M ∣ Module.finrank F E ∧ Nonempty ((i : I) → L i →ₐ[F] E) := by
  classical
  let n := M * ∏ i, Module.finrank F (L i)
  have : NeZero n := NeZero.of_pos (Nat.mul_pos hM (Finset.prod_pos fun i _ => Module.finrank_pos))
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let E := FiniteField.Extension F (ringChar F) n
  have hrank : Module.finrank F E = n := FiniteField.finrank_extension F (ringChar F) n
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_, ⟨fun i => ?_⟩⟩
  · rw [hrank]
    exact dvd_mul_right _ _
  apply Nonempty.some
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [hrank]
  exact (Finset.dvd_prod_of_mem (fun j => Module.finrank F (L j)) (Finset.mem_univ i)).trans
    (dvd_mul_left _ _)

end
end HereditaryAtomicity.PrimeCounterexample.MixedCommonSplittingField
