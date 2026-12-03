import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# The power-sum recurrence for reciprocal roots

Newton’s identities express the coefficients of a polynomial with constant
term one in terms of the power sums of its reciprocal roots.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset

private theorem coeff_eq_signed_reverse_roots_esymm {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) (hP : P.coeff 0 = 1) (i : ℕ) :
    P.coeff i = (-1 : K) ^ i * P.reverse.roots.esymm i := by
  have h₀ : P.coeff 0 ≠ 0 := by simp [hP]
  have hdeg : P.reverse.natDegree = P.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h₀), Nat.sub_zero]
  have hlc : P.reverse.leadingCoeff = 1 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h₀, hP]
  have hs := IsAlgClosed.splits P.reverse
  by_cases hi : i ≤ P.natDegree
  · have hj : P.natDegree - i ≤ P.reverse.natDegree := by
      rw [hdeg]
      exact Nat.sub_le _ _
    have hsub : P.natDegree - (P.natDegree - i) = i := by omega
    have h := Polynomial.coeff_eq_esymm_roots_of_splits hs hj
    rwa [coeff_reverse, revAt_le (Nat.sub_le _ _), hlc, hdeg, hsub, one_mul] at h
  · have hcard : P.reverse.roots.card < i := by
      rw [← hs.natDegree_eq_card_roots, hdeg]
      omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      Multiset.esymm_of_card_lt hcard, mul_zero]

private theorem multiset_newton {K : Type*} [Field K] (s : Multiset K) (n : ℕ) :
    (n : K) * s.esymm n = (-1 : K) ^ (n + 1) *
      ∑ a ∈ (antidiagonal n).filter (fun a : ℕ × ℕ => a.1 < n),
        (-1 : K) ^ a.1 * s.esymm a.1 * (s.map (fun z => z ^ a.2)).sum := by
  classical
  let I := Fin s.toList.length
  let x : I → K := s.toList.get
  have hx : (univ : Finset I).val.map x = s := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have he (i : ℕ) : MvPolynomial.aeval x (MvPolynomial.esymm I K i) = s.esymm i := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hx]
  have hp (i : ℕ) : MvPolynomial.aeval x (MvPolynomial.psum I K i) =
      (s.map (fun z => z ^ i)).sum := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    calc
      _ = (((univ : Finset I).val.map x).map (fun z => z ^ i)).sum := by
        simp only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]
      _ = _ := by rw [hx]
  have h := congrArg (fun p : MvPolynomial I K => MvPolynomial.aeval x p)
    (MvPolynomial.mul_esymm_eq_sum I K n)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, he, hp] using h

/-- The logarithmic derivative of a polynomial with constant coefficient `1`, in coefficients.
Reciprocal roots contribute with their multiplicities, including when `n` exceeds the degree. -/
theorem coeff_recurrence_reverse_roots {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) (hP : P.coeff 0 = 1) (n : ℕ) :
    (n : K) * P.coeff n = ∑ j ∈ Icc 1 n,
      -((P.reverse.roots.map (fun z => z ^ j)).sum) * P.coeff (n - j) := by
  classical
  let s := P.reverse.roots
  have hc (i : ℕ) : P.coeff i = (-1 : K) ^ i * s.esymm i :=
    coeff_eq_signed_reverse_roots_esymm P hP i
  let S := (antidiagonal n).filter (fun a : ℕ × ℕ => a.1 < n)
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (n + 1) = -1 := by
    have he : (-1 : K) ^ (n+n) = 1 := Even.neg_one_pow ⟨n, rfl⟩
    rw [← pow_add, show n + (n+1) = (n+n)+1 by omega, pow_succ, he, one_mul]
  calc
    (n : K) * P.coeff n = (-1 : K) ^ n * ((n : K) * s.esymm n) := by rw [hc]; ring
    _ = -(∑ a ∈ S, P.coeff a.1 * (s.map (fun z => z ^ a.2)).sum) := by
      rw [multiset_newton, ← mul_assoc, hsign, neg_one_mul]
      apply congrArg Neg.neg
      exact Finset.sum_congr rfl fun a _ => by rw [hc]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij' Prod.snd (fun j => (n-j, j))
      · rintro ⟨a, j⟩ h
        simp only [S, mem_filter, mem_antidiagonal] at h
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
        simp only [S, mem_filter, mem_antidiagonal]
        exact ⟨by omega, by omega⟩
      · rintro ⟨a, j⟩ h
        simp only [S, mem_filter, mem_antidiagonal] at h
        exact Prod.ext (by dsimp; omega) rfl
      · intro j _
        rfl
      · rintro ⟨a, j⟩ h
        simp only [S, mem_filter, mem_antidiagonal] at h
        have ha : n - j = a := by omega
        dsimp only [Prod.fst, Prod.snd]
        rw [ha]
        change -(P.coeff a * _) = -_ * P.coeff a
        ring

end HereditaryAtomicity.PrimeCounterexample
