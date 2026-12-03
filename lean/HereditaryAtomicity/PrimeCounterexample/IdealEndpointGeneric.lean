import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBasis
import HereditaryAtomicity.CharTwoCounterexample.OrdinaryField

/-!
# The generic ratio field in the nonprincipal ordinary step

The constant coefficient of the actual eliminant is H^q, where m=ℓq.
A primitive Newton side at that coefficient supplies generic degree m+n.
-/

open Polynomial
open scoped Polynomial WithZero

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

variable {K : Type*} [Field K]

theorem degree_eliminant (H W : K) (Q : K[X]) {m n q : ℕ}
    (hQ : Q.natDegree < n) : (eliminant H W Q m n q).natDegree = m+n := by
  have hlt : (X^m * (Q-C W)).natDegree < m+n := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow, natDegree_sub_C]
    omega
  rw [eliminant, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rwa [natDegree_X_pow]

theorem irreducible_eliminant (v : Valuation K ℤᵐ⁰) (H W : K) (Q : K[X]) {m n q : ℕ}
    (hm : 0 < m) (hQ : Q.natDegree < n) (hH : H ≠ 0)
    (hprim : (m+n).Coprime (v (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q-C W).support, v ((Q-C W).coeff j) ^ (m+n) ≤ v (H^q) ^ (n-j)) :
    Irreducible (eliminant H W Q m n q) := by
  let P := eliminant H W Q m n q
  have h0 : P.coeff 0 = H^q := by
    rw [coeff_zero_eq_aeval_zero]
    simp [P, eliminant, hm.ne']
  apply CharTwoCounterexample.OrdinaryCover.irreducible_of_primitive_newton_side v P
    (monic_eliminant H W Q hQ) (degree_eliminant H W Q hQ) (by omega)
  · rw [h0]; exact pow_ne_zero _ hH
  · rwa [h0]
  · intro i hi hil
    have hc : P.coeff i = if m ≤ i then (Q - C W).coeff (i-m) else 0 := by
      simp only [P, eliminant, coeff_add, coeff_X_pow, hil.ne, coeff_C, hi.ne', ite_false,
        zero_add, add_zero, coeff_X_pow_mul']
    rw [hc,h0]
    split_ifs with hmi
    · by_cases hmem : i-m ∈ (Q-C W).support
      · have heq : n-(i-m) = m+n-i := by omega
        exact heq ▸ hside _ hmem
      · rw [notMem_support_iff.mp hmem, map_zero, zero_pow (by omega : m+n ≠ 0)]
        exact zero_le
    · rw [map_zero, zero_pow (by omega : m+n ≠ 0)]
      exact zero_le

theorem minpoly_eliminant {E : Type*} [Field E] [Algebra K E]
    (v : Valuation K ℤᵐ⁰) (H W : K) (Q : K[X]) {m n q : ℕ} {y : E}
    (hm : 0 < m) (hQ : Q.natDegree < n) (hH : H ≠ 0)
    (hprim : (m+n).Coprime (v (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q-C W).support, v ((Q-C W).coeff j) ^ (m+n) ≤ v (H^q) ^ (n-j))
    (hy : (eliminant H W Q m n q).aeval y = 0) :
    minpoly K y = eliminant H W Q m n q :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_eliminant v H W Q hm hQ hH hprim hside)
    hy (monic_eliminant H W Q hQ)).symm

open scoped nonZeroDivisors in
/-- The primitive side proves projectivity of the actual global ordinary
extension with its original ideal J. -/
theorem projective_extension_of_primitive_side {A E : Type*} [CommRing A] [IsDomain A]
    [Field E] [Algebra A K] [FaithfulSMul A K] [Algebra A E] [Algebra K E]
    [IsScalarTower A K E] (J : Ideal A) (hI : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)))
    (v : Valuation K ℤᵐ⁰) (H W : A) (Q : A[X]) {m n q ℓ : ℕ} {y : E}
    (hm : 0 < m) (hmeq : m=ℓ*q) (hQ : Q.natDegree < n) (hy : y ≠ 0)
    (hH : J^ℓ = Ideal.span {H}) (hH0 : algebraMap A K H ≠ 0)
    (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hprim : (m+n).Coprime (v ((algebraMap A K H)^q)).log.natAbs)
    (hside : ∀ j ∈ ((Q-C W).map (algebraMap A K)).support,
      v (((Q-C W).map (algebraMap A K)).coeff j) ^ (m+n) ≤ v ((algebraMap A K H)^q) ^ (n-j)) :
    Module.Projective A (extension J y) := by
  let g := algebraMap A K
  let P := eliminant (g H) (g W) (Q.map g) m n q
  have hmap : (eliminant H W Q m n q).map g = P := by simp [eliminant, P]
  have hdeg : (Q.map g).natDegree < n := natDegree_map_le.trans_lt hQ
  have hmin : minpoly K y = P := by
    apply minpoly_eliminant v _ _ _ hm hdeg hH0 hprim
    · simpa only [Polynomial.map_sub, Polynomial.map_C] using hside
    · change P.aeval y = 0
      rw [← hmap, aeval_map_algebraMap]
      exact hgen
  apply projective_extension J hI hm hmeq hQ hy hH hgen
  apply independent_powers_of_degree (K := K)
  rw [hmin, degree_eliminant _ _ _ hdeg]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
