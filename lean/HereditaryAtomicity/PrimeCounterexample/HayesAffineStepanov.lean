import HereditaryAtomicity.PrimeCounterexample.HayesAffineFunctionField
import HereditaryAtomicity.PrimeCounterexample.StepanovPuncturedBound
import HereditaryAtomicity.PrimeCounterexample.StepanovRationalPlace

/-! # The twisted Stepanov bound on the affine Hayes model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

open Polynomial
open scoped RatFunc

universe u v
variable (k : Type u) [Field k]

private theorem constants_agree (q l r : ℕ) (a : k) :
    affinePolynomialMap k q l r (Polynomial.C a) =
      (algebraMap (LaurentPolynomial k) _ (algebraMap k (LaurentPolynomial k) a)) := by
  simp only [affinePolynomialMap, affineMap, RingHom.comp_apply, puncturedMap_base, polynomialMap_C,
    LaurentPolynomial.C_eq_algebraMap]

private theorem bound_over_generic_field [Fintype k] {p j : ℕ} [Fact p.Prime] [CharP k p]
    (hj : 0 < j) (l r : ℕ) [IsDomain (HayesAffineCoordinateRing k (p^j) l r)] (K : Type*) [Field K]
    [Algebra (HayesAffineCoordinateRing k (p^j) l r) K]
    [IsFractionRing (HayesAffineCoordinateRing k (p^j) l r) K] :
    let q := p^j
    let A := HayesAffineCoordinateRing k q l r
    let _ := hayesAffineBaseAlgebra k q l r
    let _ := (affineMap k q l r).toAlgebra
    (A →ₐ[k] k) → ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
      ∀ (Ω : Type v) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (τ : A ≃ₐ[Base k] A),
        let S := {f : A →ₐ[k] Ω | ∀ a, f (τ a) = f a ^ (p^e*p^e)}
        S.Finite ∧ S.ncard ≤ p^e*p^e + (2*g+1)*p^e := by
  classical
  let q := p^j
  let A := HayesAffineCoordinateRing k q l r
  let := hayesAffineBaseAlgebra k q l r
  let := (affineMap k q l r).toAlgebra
  let := (affinePolynomialMap k q l r).toAlgebra
  let := ((algebraMap A K).comp (affinePolynomialMap k q l r)).toAlgebra
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let := affineRationalAlgebra k hj l r K
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun x => (constants_agree k q l r x).symm
  have : IsScalarTower k[X] (Base k) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap A K) (constants_agree k q l r x).symm
  have : IsScalarTower k[X] k⟮X⟯ K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := RatFunc k) (g := (algebraMap A K).comp (affinePolynomialMap k q l r))
      ((IsFractionRing.injective A K).comp (affinePolynomialMap_injective k hj l r)) x).symm
  obtain ⟨hff, hsep⟩ := affine_functionField k hj l r K
  have := affine_dedekind k hj l r
  obtain ⟨hfin, _, _, _⟩ := affine_finite_free_etale k hj l r
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  dsimp only
  intro φ
  obtain ⟨P, _, hP⟩ := StepanovPlaces.exists_degree_one_place_of_normal_chart k K A φ
  obtain ⟨g,H⟩ := StepanovAffinePoints.exists_punctured_twisted_point_bound k K A (Rₜ := Base k) (t := X) p (.inl P) hP
  refine ⟨g, ?_⟩
  intro e he Ω _ _ _ τ
  exact H e he Ω (τ.restrictScalars k[X])

/-- On an integral Hayes model with a rational point, a single constant bounds
every deck-twisted point count over the even extensions of the prime field.
The exponent q defining the cover can differ from the size of the constant field. -/
theorem exists_affine_twisted_point_bound [Fintype k] {p j : ℕ} [Fact p.Prime] [CharP k p]
    (hj : 0 < j) (l r : ℕ) [IsDomain (HayesAffineCoordinateRing k (p^j) l r)] :
    let q := p^j
    let A := HayesAffineCoordinateRing k q l r
    let _ := hayesAffineBaseAlgebra k q l r
    let _ := (affineMap k q l r).toAlgebra
    (A →ₐ[k] k) → ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
      ∀ (Ω : Type v) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (τ : A ≃ₐ[Base k] A),
        let S := {f : A →ₐ[k] Ω | ∀ a, f (τ a) = f a ^ (p^e*p^e)}
        S.Finite ∧ S.ncard ≤ p^e*p^e + (2*g+1)*p^e := by
  exact bound_over_generic_field k hj l r (FractionRing (HayesAffineCoordinateRing k (p^j) l r))

end HereditaryAtomicity.PrimeCounterexample.HayesKummerChart
