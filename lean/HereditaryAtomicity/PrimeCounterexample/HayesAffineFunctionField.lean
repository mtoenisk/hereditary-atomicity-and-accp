import HereditaryAtomicity.PrimeCounterexample.HayesAffineKummer
import HereditaryAtomicity.PrimeCounterexample.StepanovSeparableChart
import Mathlib.RingTheory.Unramified.Dedekind

/-! # The Hayes generic field over the invariant punctured line -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

open Polynomial

universe u
variable (k : Type u) [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

private theorem base_dedekind : IsDedekindDomain (Base k) :=
  IsLocalization.isDedekindDomain k[X] (powers_le_nonZeroDivisors_of_noZeroDivisors
    (Polynomial.X_ne_zero : (X : k[X]) ≠ 0)) (Base k)

/-- Once the coordinate tower is a domain, it is already normal; its local rings
at all closed points are discrete valuation rings. -/
theorem affine_dedekind (he : 0 < e) (l r : ℕ)
    [IsDomain (HayesAffineCoordinateRing k (p^e) l r)] :
    IsDedekindDomain (HayesAffineCoordinateRing k (p^e) l r) := by
  let S := HayesAffineCoordinateRing k (p^e) l r
  let := (affineMap k (p^e) l r).toAlgebra
  have := base_dedekind k
  obtain ⟨hfin, _, het, _⟩ := affine_finite_free_etale k he l r
  exact IsDedekindDomain.of_formallyUnramified (Base k) S

/-- The action of k(t), with t=−x^(q−1), on the generic field of the tower. -/
@[instance_reducible] def affineRationalAlgebra (he : 0 < e) (l r : ℕ) (K : Type*) [Field K]
    [Algebra (HayesAffineCoordinateRing k (p^e) l r) K]
    [IsFractionRing (HayesAffineCoordinateRing k (p^e) l r) K] : Algebra (RatFunc k) K :=
  let S := HayesAffineCoordinateRing k (p^e) l r
  let g := (algebraMap S K).comp (affinePolynomialMap k (p^e) l r)
  (IsFractionRing.lift (K := RatFunc k) (g := g)
    ((IsFractionRing.injective S K).comp (affinePolynomialMap_injective k he l r))).toAlgebra

/-- At the generic point the Hayes map to the invariant t-line defines a
finite separable function field, with its specified rational-function action. -/
theorem affine_functionField (he : 0 < e) (l r : ℕ) (K : Type*) [Field K]
    [Algebra (HayesAffineCoordinateRing k (p^e) l r) K]
    [IsFractionRing (HayesAffineCoordinateRing k (p^e) l r) K] :
    letI := affineRationalAlgebra k he l r K
    FunctionField k K ∧ Algebra.IsSeparable (RatFunc k) K := by
  let q := p^e
  let S := HayesAffineCoordinateRing k q l r
  let := (affineMap k q l r).toAlgebra
  let := (affinePolynomialMap k q l r).toAlgebra
  let := ((algebraMap S K).comp (affinePolynomialMap k q l r)).toAlgebra
  have : IsScalarTower k[X] (Base k) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hfin, _, het, _⟩ := affine_finite_free_etale k he l r
  exact StepanovSeparableChart.punctured_functionField k (Base k) S K
    (affinePolynomialMap_injective k he l r)

end HereditaryAtomicity.PrimeCounterexample.HayesKummerChart
