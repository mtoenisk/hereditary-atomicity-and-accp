import HereditaryAtomicity.PrimeCounterexample.HayesClasses
import HereditaryAtomicity.PrimeCounterexample.HsuPrimePowers
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# From Hayes character sums to prescribed irreducibles

Finite character orthogonality projects extension-field points onto the desired
class. Its nonprincipal terms are the sums estimated using the Riemann
hypothesis for the character L-polynomials.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Finset Polynomial
open scoped Classical

/-- Fourier inversion in a finite abelian group turns a uniform bound for
nontrivial character sums into a lower bound for every fibre. -/
theorem card_fibre_ge_of_character_sums {G T : Type*} [AddCommGroup G] [Fintype G] [Fintype T]
    (f : T → G) (a : G) {B : ℝ} (hB : 0 ≤ B)
    (hchar : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖∑ t, χ (f t)‖ ≤ B) :
    (Fintype.card T : ℝ) / Fintype.card G - B ≤
      ((Finset.univ.filter (fun t => f t = a)).card : ℝ) := by
  let s := Finset.univ.filter fun t => f t = a
  let S (χ : AddChar G ℂ) := ∑ t, χ (f t - a)
  have hsum : ∑ χ, S χ = (s.card : ℂ) * Fintype.card G := by
    unfold S
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    rw [← Finset.sum_filter]
    simp [s]
  have htriv : S 0 = Fintype.card T := by simp [S]
  let nontrivial := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  have hrest : ∑ χ ∈ nontrivial, S χ = (s.card : ℂ) * Fintype.card G - Fintype.card T := by
    apply eq_sub_iff_add_eq.mpr
    rw [← htriv, ← hsum]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hterm (χ : AddChar G ℂ) (hχ : χ ∈ nontrivial) : ‖S χ‖ ≤ B := by
    simp only [S, sub_eq_add_neg, AddChar.map_add_eq_mul, ← Finset.sum_mul, norm_mul,
      AddChar.norm_apply, mul_one]
    exact hchar χ (Finset.ne_of_mem_erase hχ)
  have hnorm : ‖∑ χ ∈ nontrivial, S χ‖ ≤ (Fintype.card G : ℝ) * B := calc
    _ ≤ ∑ χ ∈ nontrivial, ‖S χ‖ := norm_sum_le ..
    _ ≤ ∑ _χ ∈ nontrivial, B := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast (Finset.card_le_univ nontrivial).trans_eq AddChar.card_eq
  rw [hrest] at hnorm
  have hlo := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnorm)
  simp at hlo
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hG).mpr
  change _ ≤ (s.card + B) * (Fintype.card G : ℝ)
  linarith

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F]

omit [Fintype k] in
private theorem extensionPoint_monic (N : ℕ) (t : F) :
    (extensionPointPolynomial k N t).Monic :=
  (minpoly.monic (Algebra.IsIntegral.isIntegral t)).pow _

omit [Fintype k] in
private theorem extensionPoint_const_ne_zero (N : ℕ) (t : Fˣ) :
    (extensionPointPolynomial k N (t : F)).coeff 0 ≠ 0 := by
  rw [extensionPointPolynomial, ← constantCoeff_apply, map_pow]
  exact pow_ne_zero _ (minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (t : F)) t.ne_zero)

private theorem extensionPoint_degree {N : ℕ} (hk : Fintype.card F = Fintype.card k ^ N)
    (t : F) : (extensionPointPolynomial k N t).natDegree = N := by
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) t)
  have hd : (minpoly k t).natDegree ∣ N := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
    (minpoly.dvd k t (by simp [Nat.card_eq_fintype_card, ← hk, FiniteField.pow_card]))
  exact (natDegree_pow _ _).trans (Nat.div_mul_cancel hd)

/-- The Hayes class of the prime power supplied by a nonzero extension
element, written additively for mathlib's complex character dual. -/
noncomputable def extensionPointClass (k : Type*) [Field k] [Fintype k] {F : Type*}
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) (t : Fˣ) : Additive (HayesClassGroup k l r) :=
  Additive.ofMul (hayesClass l r (extensionPointPolynomial k N (t : F))
    (extensionPoint_monic N _) (extensionPoint_const_ne_zero N t))

/-- Sufficient nonprincipal character estimate for the lower half of Hsu's
corollary, without a hypothesis counting primes or counting a Hayes class. -/
theorem hsu_bound_of_hayes_character_sums {N l r : ℕ} (hN : 0 < N) (hl : l ≤ N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (f : k[X]) (hm : f.Monic) (hd : f.natDegree = N)
    (hc : f.coeff 0 ≠ 0)
    (hchar : ∀ χ : AddChar (Additive (HayesClassGroup k l r)) ℂ, χ ≠ 0 →
      ‖∑ t : Fˣ, χ (extensionPointClass k N l r t)‖ ≤
        (l + (r + 1) : ℝ) * (Fintype.card k : ℝ) ^ ((N : ℝ) / 2)) :
    let q := (Fintype.card k : ℝ)
    (q ^ N - (l + 3 + (r + 1) : ℝ) * q ^ ((N : ℝ) / 2 + l + (r + 1))) /
      (q ^ l * (q ^ r * (q - 1)) * N) ≤
        (prescribedIrreducibles N (fun j : Fin l => f.coeff (N - (j.val + 1)))
          (fun j : Fin (r + 1) => f.coeff j)).card := by
  let G := Additive (HayesClassGroup k l r)
  let : Fintype G := Fintype.ofFinite G
  let q := (Fintype.card k : ℝ)
  let B := (l + (r + 1) : ℝ) * q ^ ((N : ℝ) / 2)
  let a : G := Additive.ofMul (hayesClass l r f hm hc)
  let φ (t : Fˣ) : G := extensionPointClass k N l r t
  let top (j : Fin l) := f.coeff (N - (j.val + 1))
  let bottom (j : Fin (r + 1)) := f.coeff j
  let units : Finset Fˣ := univ.filter (fun t : Fˣ => φ t = a)
  have hq : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card k)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound := card_fibre_ge_of_character_sums φ a hB hchar
  have hle : units.card ≤ (pointsInCoefficientClass F N top bottom).card := by
    apply Finset.card_le_card_of_injOn Units.val
    · intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (hayesClass_eq_iff_matches hl f _ hm (extensionPoint_monic N (t : F)) hd
        (extensionPoint_degree hcard _) hc (extensionPoint_const_ne_zero N t)).mp
      exact (Finset.mem_filter.mp ht).2
    · exact Units.val_injective.injOn
  have hG : (Fintype.card G : ℝ) = q ^ l * (q ^ r * (q - 1)) := by
    rw [Fintype.card_eq_nat_card]
    change (Nat.card (HayesClassGroup k l r) : ℝ) = _
    rw [natCard_hayesClassGroup, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
  have hGC : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hunitcard : (Fintype.card Fˣ : ℝ) = q ^ N - 1 := by
    rw [Fintype.card_units, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card),
      hcard, Nat.cast_pow, Nat.cast_one]
  have hone : 1 / (Fintype.card G : ℝ) ≤ q ^ ((N : ℝ) / 2) :=
    (div_le_self (by norm_num) hGC).trans (Real.one_le_rpow hq.le (by positivity))
  have hcount : q ^ N / (q ^ l * (q ^ r * (q - 1))) -
      (l + (r + 1) + 1 : ℝ) * q ^ ((N : ℝ) / 2) ≤ (pointsInCoefficientClass F N top bottom).card := by
    have hclean : (Fintype.card Fˣ : ℝ) / (Fintype.card G : ℝ) - B ≤ units.card := by
      convert hbound using 1
      congr 2
      ext t
      simp [units]
    rw [hunitcard, sub_div] at hclean
    rw [← hG]
    dsimp only [B] at hclean
    linarith [Nat.cast_le (α := ℝ).mpr hle]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_succ] using
    hsu_bound_of_extension_point_estimate hN (Nat.zero_lt_succ r) hcard top bottom
      (by simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_succ] using hcount)

/-- The character estimate over one canonical extension of each positive
degree. The top window at infinity and the modulus at zero both enter its
Hayes class group. -/
def HayesCharacterEstimate (k : Type*) [Field k] [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ (N l r : ℕ) [NeZero N], l + (r + 1) ≤ N →
    let F := FiniteField.Extension k p N
    let _ : Fintype F := Fintype.ofFinite F
    ∀ χ : AddChar (Additive (HayesClassGroup k l r)) ℂ, χ ≠ 0 →
      ‖∑ t : Fˣ, χ (extensionPointClass k N l r t)‖ ≤
        (l + (r + 1) : ℝ) * (Fintype.card k : ℝ) ^ ((N : ℝ) / 2)

/-- The explicit character estimate suffices for the arithmetic hypothesis
of the fixed-field construction in every characteristic. -/
theorem hsuCoefficientEstimate_of_hayesCharacterEstimate
    (p : ℕ) [Fact p.Prime] [CharP k p] (hχ : HayesCharacterEstimate k p) :
    HsuCoefficientEstimate k := by
  intro N l h hN hh hfit f hm hd hc
  cases h with
  | zero => omega
  | succ r =>
    have : NeZero N := ⟨hN.ne'⟩
    let F := FiniteField.Extension k p N
    let : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = (Fintype.card k) ^ N := by
      simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p N
    simpa only [Nat.cast_succ, Nat.succ_sub_one] using
      hsu_bound_of_hayes_character_sums hN (by omega : l ≤ N) hcard f hm hd hc (hχ N l r hfit)

end HereditaryAtomicity.PrimeCounterexample
