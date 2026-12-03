import HereditaryAtomicity.PrimeCounterexample.HayesKummerChart
import HereditaryAtomicity.PrimeCounterexample.HayesAffineTower

/-! # The affine Hayes tower over its invariant parameter -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

open Polynomial LaurentPolynomial

universe u
variable (k : Type u) [Field k]

/-- On the full affine tower the invariant parameter maps to −x^(q−1). -/
def affineMap (q l r : ℕ) : Base k →+* HayesAffineCoordinateRing k q l r :=
  (algebraMap (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r)).comp
    (puncturedMap k (q-1))

@[simp] theorem affineMap_parameter (q l r : ℕ) :
    affineMap k q l r (parameter k) =
      -(algebraMap (LaurentPolynomial k) _ (T ((q-1 : ℕ) : ℤ))) := by
  simp [affineMap]

/-- The complete tower is finite free étale over the invariant punctured line.
Its rank is (q−1)q^(l+r), including the Kummer change of parameter. -/
theorem affine_finite_free_etale {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e) (l r : ℕ) :
    let q := p^e
    let S := HayesAffineCoordinateRing k q l r
    letI := (affineMap k q l r).toAlgebra
    Module.Finite (Base k) S ∧ Module.Free (Base k) S ∧ Algebra.Etale (Base k) S ∧
      Module.finrank (Base k) S = (q-1)*q^(l+r) := by
  let q := p^e
  let B := LaurentPolynomial k
  let S := HayesAffineCoordinateRing k q l r
  let := (puncturedMap k (q-1)).toAlgebra
  let := (affineMap k q l r).toAlgebra
  have : IsScalarTower (Base k) B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt he.ne'
  have hqk : (q : k) = 0 := (CharP.cast_eq_zero_iff k p _).mpr (dvd_pow (dvd_refl p) he.ne')
  have hn : ((q-1 : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_sub hq.le, Nat.cast_one, hqk, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨hfin, hfree, hdim, het⟩ := finite_free_etale k (by omega : 0 < q-1) hn
  obtain ⟨hfin', hfree', het', hdim'⟩ := hayesAffineCoordinateRing_finite_free_etale k he l r
  refine ⟨Module.Finite.trans B S, Module.Free.of_basis
    ((Module.Free.chooseBasis (Base k) B).smulTower (Module.Free.chooseBasis B S)),
    Algebra.Etale.comp (Base k) B S, ?_⟩
  rw [← Module.finrank_mul_finrank (Base k) B S, hdim, hdim']

/-- The polynomial map used to form the finite-chart normalization. -/
def affinePolynomialMap (q l r : ℕ) : k[X] →+* HayesAffineCoordinateRing k q l r :=
  (affineMap k q l r).comp (algebraMap k[X] (Base k))

@[simp] theorem affinePolynomialMap_X (q l r : ℕ) :
    affinePolynomialMap k q l r X =
      -(algebraMap (LaurentPolynomial k) _ (T ((q-1 : ℕ) : ℤ))) :=
  affineMap_parameter k q l r

theorem affinePolynomialMap_injective {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e) (l r : ℕ) :
    Function.Injective (affinePolynomialMap k (p^e) l r) := by
  let q := p^e
  let S := HayesAffineCoordinateRing k q l r
  let := (affineMap k q l r).toAlgebra
  obtain ⟨_, hfree, _, hdim⟩ := affine_finite_free_etale k he l r
  have hq : 1 < q := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := Base k) (by
    rw [hdim]
    exact Nat.mul_pos (by omega) (pow_pos (by omega : 0 < q) _))
  exact (FaithfulSMul.algebraMap_injective (Base k) S).comp
    (IsLocalization.injective (Base k) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Polynomial.X_ne_zero : (X : k[X]) ≠ 0)))

end HereditaryAtomicity.PrimeCounterexample.HayesKummerChart
