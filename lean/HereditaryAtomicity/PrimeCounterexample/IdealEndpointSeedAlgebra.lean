import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBoundary
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The polynomial base of the weighted endpoint

The variable indexed by `none` is the coordinate `t`. Separating that variable
turns the endpoint into its monic presentation over a univariate polynomial ring.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

variable (σ k : Type*) [Field k]

/-- Separate the affine parameter from the transverse polynomial variables. -/
scoped instance coordinateCoefficientAlgebra :
    Algebra (MvPolynomial (Option σ) k) (Parameters σ k)[X] :=
  (MvPolynomial.optionEquivLeft k σ).toRingEquiv.toRingHom.toAlgebra

/-- The finite stage structure over the transverse coordinates and the parameter `t`. -/
scoped instance coordinateAlgebra (ℓ b : ℕ) :
    Algebra (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) :=
  inferInstanceAs (Algebra (MvPolynomial (Option σ) k)
    (AdjoinRoot (equation (Parameters σ k) ℓ b)))

variable {σ k} {ℓ b : ℕ}

theorem coordinate_algebraMap_apply (q : MvPolynomial (Option σ) k) :
    algebraMap _ (Coordinates σ k ℓ b) q =
      AdjoinRoot.of _ (MvPolynomial.optionEquivLeft k σ q) := rfl

theorem coordinate_algebraMap_symm (q : (Parameters σ k)[X]) :
    algebraMap _ (Coordinates σ k ℓ b) ((MvPolynomial.optionEquivLeft k σ).symm q) =
      AdjoinRoot.of _ q := by
  rw [coordinate_algebraMap_apply, AlgEquiv.apply_symm_apply]

theorem coordinate_algebraMap_X_none :
    algebraMap _ (Coordinates σ k ℓ b) (MvPolynomial.X none : MvPolynomial (Option σ) k) =
      t (Parameters σ k) ℓ b := by
  rw [coordinate_algebraMap_apply, MvPolynomial.optionEquivLeft_X_none]
  rfl

theorem coordinate_faithful (hℓ : 0 < ℓ) :
    FaithfulSMul (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) := by
  apply (faithfulSMul_iff_algebraMap_injective ..).mpr
  have hdeg : 0 < (equation (Parameters σ k) ℓ b).degree := by
    rw [equation, degree_X_pow_sub_C hℓ]
    exact_mod_cast hℓ
  exact (AdjoinRoot.of.injective_of_monic_of_degree_pos (equation_monic _ hℓ) hdeg).comp
    (MvPolynomial.optionEquivLeft k σ).injective

private theorem coordinate_module (hℓ : 0 < ℓ) :
    (Module.Finite (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) ∧
      Module.Free (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b)) ∧
    Module.finrank (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) = ℓ := by
  let S := MvPolynomial (Option σ) k
  let R := (Parameters σ k)[X]
  let B := Coordinates σ k ℓ b
  let E := MvPolynomial.optionEquivLeft k σ
  let e : S ≃ₗ[S] R := LinearEquiv.ofBijective (Algebra.linearMap S R) E.bijective
  let : Module.Finite S R := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : Module.Free S R := Module.Free.of_equiv e
  obtain ⟨hfinite, hfree⟩ := finite_free (Parameters σ k) (b := b) hℓ
  refine ⟨⟨Module.Finite.trans R B, Module.Free.trans (S := R)⟩, ?_⟩
  have hSR : Module.finrank S R = 1 := Module.finrank_of_bijective_algebraMap E.bijective
  rw [← Module.finrank_mul_finrank S R B, hSR, one_mul]
  exact (AdjoinRoot.powerBasis' (equation_monic (Parameters σ k) (b := b) hℓ)).finrank.trans
    (natDegree_X_pow_sub_C (r := X ^ b - X))

theorem coordinate_finite_free (hℓ : 0 < ℓ) :
    Module.Finite (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) ∧
      Module.Free (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) :=
  (coordinate_module hℓ).1

theorem coordinate_finrank (hℓ : 0 < ℓ) :
    Module.finrank (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b) = ℓ :=
  (coordinate_module hℓ).2

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed
