import HereditaryAtomicity.PrimeCounterexample.PrescribedCoefficients
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing proper prime powers from counts in a Hayes class

An element of the degree-`N` extension contributes the `N / d` power of its
degree-`d` minimal polynomial. The contribution from all proper divisors
`d` of `N` is bounded uniformly in the prescribed coefficients.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F]

/-- The polynomial counted with multiplicity by a point of the extension.
It is the minimal polynomial for elements of full degree. -/
noncomputable def extensionPointPolynomial (k : Type*) [Field k] {F : Type*} [Field F]
    [Algebra k F] (N : ℕ) (t : F) : k[X] :=
  (minpoly k t) ^ (N / (minpoly k t).natDegree)

/-- The extension-field points whose prime powers meet the two requested
coefficient windows. -/
noncomputable def pointsInCoefficientClass (F : Type*) [Field F] [Fintype F] [Algebra k F]
    (N : ℕ) {l h : ℕ} (top : Fin l → k) (bottom : Fin h → k) : Finset F :=
  Finset.univ.filter fun t => MatchesCoefficients N top bottom (extensionPointPolynomial k N t)

/-- All possible proper-degree points in a degree-`N` extension are among
the roots of the smaller Frobenius equations. -/
private noncomputable def properDegreeRoots (k F : Type*) [Field k] [Fintype k] [Field F]
    (N : ℕ) : Finset F :=
  (Finset.range (N / 2)).biUnion fun j =>
    ((X : F[X]) ^ (Fintype.card k) ^ (j + 1) - X).roots.toFinset

omit [Fintype F] [Algebra k F] in
private theorem card_properDegreeRoots_le (N : ℕ) :
    (properDegreeRoots k F N).card ≤ 2 * Fintype.card k ^ (N / 2) := by
  let q := Fintype.card k
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hsum (r : ℕ) : ∑ j ∈ Finset.range r, q ^ (j + 1) ≤ 2 * q ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ q r]
      have h := Nat.mul_le_mul_left (q ^ r) hq
      omega
  unfold properDegreeRoots
  apply Finset.card_biUnion_le.trans
  apply le_trans _ (hsum _)
  apply Finset.sum_le_sum
  intro j _
  let P : F[X] := X ^ q ^ (j + 1) - X
  change P.roots.toFinset.card ≤ q ^ (j + 1)
  apply (Multiset.toFinset_card_le _).trans
  apply P.card_roots'.trans
  apply (natDegree_sub_le _ _).trans
  simp only [natDegree_X_pow, natDegree_X, max_le_iff, le_refl, true_and]
  exact Nat.one_le_pow _ _ (by omega)

private theorem mem_properDegreeRoots_of_ne {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (t : F)
    (hne : (minpoly k t).natDegree ≠ N) : t ∈ properDegreeRoots k F N := by
  let d := (minpoly k t).natDegree
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) t)
  have hd : 0 < d := hirr.natDegree_pos
  have hdvd : d ∣ N := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
    (minpoly.dvd k t (by simp [aeval_X, Nat.card_eq_fintype_card, ← hcard, FiniteField.pow_card]))
  have hhalf : d ≤ N / 2 := by
    obtain ⟨a, ha⟩ := hdvd
    have htwo : 2 ≤ a := by
      rcases a with _ | a
      · simp_all
      rcases a with _ | a
      · simp_all [d]
      omega
    have hge := Nat.mul_le_mul_left d htwo
    omega
  have hsub : minpoly k t ∣ X ^ (Nat.card k) ^ d - X :=
    hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  obtain ⟨g, hg⟩ := hsub
  have ht : aeval t ((X : k[X]) ^ (Nat.card k) ^ d - X) = 0 := by
    rw [hg, map_mul, minpoly.aeval, zero_mul]
  have hpow : t ^ Fintype.card k ^ d - t = 0 := by
    simpa only [map_sub, map_pow, aeval_X, Nat.card_eq_fintype_card] using ht
  unfold properDegreeRoots
  refine Finset.mem_biUnion.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [show d - 1 + 1 = d by omega, Multiset.mem_toFinset]
  apply (mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero F hd.ne'
    (Fintype.one_lt_card : 1 < Fintype.card k))).mpr
  simpa only [IsRoot, eval_sub, eval_pow, eval_X] using hpow

/-- Removing lower-degree extension points loses at most
`2*q^(N/2)`. Each surviving degree-`N` irreducible accounts for at most
`N` points, over every admissible choice of leading and trailing coefficients. -/
theorem pointsInCoefficientClass_card_le {N l h : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (top : Fin l → k) (bottom : Fin h → k) :
    (pointsInCoefficientClass F N top bottom).card ≤
      (prescribedIrreducibles N top bottom).card * N + 2 * Fintype.card k ^ (N / 2) := by
  let s := prescribedIrreducibles N top bottom
  let roots (f : k[X]) := (f.map (algebraMap k F)).roots.toFinset
  have hcover : pointsInCoefficientClass F N top bottom ⊆
      s.biUnion roots ∪ properDegreeRoots k F N := by
    intro t ht
    by_cases hd : (minpoly k t).natDegree = N
    · apply Finset.mem_union_left
      have hm := Finset.mem_filter.mp ht |>.2
      change MatchesCoefficients N top bottom (extensionPointPolynomial k N t) at hm
      rw [extensionPointPolynomial, hd, Nat.div_self hN, pow_one] at hm
      have hint := Algebra.IsIntegral.isIntegral (R := k) t
      refine Finset.mem_biUnion.mpr ⟨minpoly k t, mem_prescribedIrreducibles.mpr
        ⟨minpoly.monic hint, hd, minpoly.irreducible hint, hm⟩, ?_⟩
      change t ∈ ((minpoly k t).map (algebraMap k F)).roots.toFinset
      rw [Multiset.mem_toFinset]
      apply (mem_roots (map_ne_zero (minpoly.ne_zero hint))).mpr
      simpa only [IsRoot, eval_map, aeval_def] using minpoly.aeval k t
    · exact Finset.mem_union_right _ (mem_properDegreeRoots_of_ne hN hcard t hd)
  apply (Finset.card_le_card hcover).trans (Finset.card_union_le .. |>.trans ?_)
  apply Nat.add_le_add _ (card_properDegreeRoots_le N)
  apply Finset.card_biUnion_le_card_mul
  intro f hf
  have hdeg := (mem_prescribedIrreducibles.mp hf).2.1
  exact (Multiset.toFinset_card_le _).trans (f.card_roots_map_le_natDegree.trans_eq hdeg)

/-- The lower half of Hsu’s estimate follows from equidistribution of extension
points in the two-sided coefficient class. This isolates the character-sum
estimate from the elementary cost of the proper prime powers. -/
theorem hsu_bound_of_extension_point_estimate {N l h : ℕ} (hN : 0 < N) (hh : 0 < h)
    (hcard : Fintype.card F = Fintype.card k ^ N) (top : Fin l → k) (bottom : Fin h → k)
    (hpoints : let q := (Fintype.card k : ℝ)
      q ^ N / (q ^ l * (q ^ (h - 1) * (q - 1))) -
        (l + h + 1 : ℝ) * q ^ ((N : ℝ) / 2) ≤
          (pointsInCoefficientClass F N top bottom).card) :
    let q := (Fintype.card k : ℝ)
    (q ^ N - (l + 3 + h : ℝ) * q ^ ((N : ℝ) / 2 + l + h)) /
      (q ^ l * (q ^ (h - 1) * (q - 1)) * N) ≤ (prescribedIrreducibles N top bottom).card := by
  let q := (Fintype.card k : ℝ)
  let G := q ^ l * (q ^ (h - 1) * (q - 1))
  let count := ((prescribedIrreducibles N top bottom).card : ℝ)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card k)
  have hG : 0 < G := by dsimp [G]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : q ^ N / G - (l + h + 1 : ℝ) * q ^ ((N : ℝ) / 2) ≤
      (pointsInCoefficientClass F N top bottom).card := hpoints
  have hhigh : ((pointsInCoefficientClass F N top bottom).card : ℝ) ≤
      count * N + 2 * q ^ (N / 2) := by
    dsimp [count, q]
    exact_mod_cast pointsInCoefficientClass_card_le hN hcard top bottom
  have hf : q ^ (N / 2) ≤ q ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hn : (↑(N / 2) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
    linarith
  have hmain : q ^ N ≤ (count * N + (l + 3 + h : ℝ) * q ^ ((N : ℝ) / 2)) * G := by
    apply (div_le_iff₀ hG).mp
    linarith
  have hGle : G ≤ q ^ (l + h) := by
    dsimp [G]
    rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ q ^ (h - 1) * q := by gcongr; linarith
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hh]
  have he : q ^ ((N : ℝ) / 2 + l + h) = q ^ ((N : ℝ) / 2) * q ^ (l + h) := by
    rw [Real.rpow_add (by linarith : 0 < q), Real.rpow_add (by linarith : 0 < q),
      Real.rpow_natCast, Real.rpow_natCast, pow_add, mul_assoc]
  change (q ^ N - _ * q ^ ((N : ℝ) / 2 + l + h)) / (G * N) ≤ count
  apply (div_le_iff₀ (mul_pos hG hNr)).mpr
  rw [he]
  have herror := mul_le_mul_of_nonneg_left hGle
    (show 0 ≤ (l + 3 + h : ℝ) * q ^ ((N : ℝ) / 2) by positivity)
  linarith only [hmain, herror]

end HereditaryAtomicity.PrimeCounterexample
