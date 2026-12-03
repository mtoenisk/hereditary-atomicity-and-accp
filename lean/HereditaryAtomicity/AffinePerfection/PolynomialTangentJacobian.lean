import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Jacobian minors and tangent equations at polynomial rational points

We index a Jacobian minor by coordinate directions in the rows and polynomial
relations in the columns, as in a standard-smooth presentation.
-/

open Module MvPolynomial

namespace HereditaryAtomicity.AffinePerfection

variable {k σ ι : Type*} [Field k]

/-- The coordinate tangent vector at a rational point, acting on the
cotangent class of a polynomial by evaluating its partial derivative. -/
noncomputable def polynomialCoordinateTangent (x : MvPolynomial σ k →ₐ[k] k) (s : σ) :
    Dual k (RingHom.ker x.toRingHom).Cotangent :=
  let M := RingHom.ker x.toRingHom
  Ideal.Cotangent.lift ((x.toLinearMap.comp (pderiv s).toLinearMap).comp
    (M.subtype.restrictScalars k)) <| by
    intro a b
    change x (pderiv s ((a : MvPolynomial σ k) * b)) = 0
    simp [show x a = 0 from a.property, show x b = 0 from b.property]

theorem polynomialCoordinateTangent_apply (x : MvPolynomial σ k →ₐ[k] k) (s : σ)
    (f : RingHom.ker x.toRingHom) :
    polynomialCoordinateTangent x s ((RingHom.ker x.toRingHom).toCotangent f) =
      x (pderiv s f) := rfl

/-- The tangent map of a tuple of polynomial equations at a common zero. -/
noncomputable def polynomialTangentEvaluation (x : MvPolynomial σ k →ₐ[k] k)
    (f : ι → MvPolynomial σ k) (hf : ∀ j, f j ∈ RingHom.ker x.toRingHom) :
    Dual k (RingHom.ker x.toRingHom).Cotangent →ₗ[k] (ι → k) :=
  LinearMap.pi (fun j => Dual.eval k _ ((RingHom.ker x.toRingHom).toCotangent ⟨f j, hf j⟩))

/-- An invertible evaluated Jacobian minor yields surjectivity on tangent
spaces. All target values are realized by linear combinations of the selected
coordinate directions. -/
theorem polynomial_tangent_map_surjective_of_jacobian_det [Fintype ι] [DecidableEq ι]
    (x : MvPolynomial σ k →ₐ[k] k) (f : ι → MvPolynomial σ k)
    (hf : ∀ j, f j ∈ RingHom.ker x.toRingHom) (s : ι → σ)
    (hdet : (Matrix.of fun i j => x (pderiv (s i) (f j))).det ≠ 0) :
    Function.Surjective (polynomialTangentEvaluation x f hf) := by
  let J := Matrix.of fun i j => x (pderiv (s i) (f j))
  have hJ : IsUnit J := J.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  intro b
  obtain ⟨a, ha⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hJ b
  refine ⟨∑ i, a i • polynomialCoordinateTangent x (s i), funext fun j => ?_⟩
  change (∑ i, a i • polynomialCoordinateTangent x (s i))
    ((RingHom.ker x.toRingHom).toCotangent ⟨f j, hf j⟩) = b j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, polynomialCoordinateTangent_apply,
    smul_eq_mul]
  exact congrFun ha j

end HereditaryAtomicity.AffinePerfection
