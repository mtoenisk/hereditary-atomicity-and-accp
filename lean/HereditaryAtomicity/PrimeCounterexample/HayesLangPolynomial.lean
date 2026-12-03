import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination

/-! # Solving the Lang equations for successive coefficients -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {q : ℕ}

/-- The next coefficient of a truncated Frobenius equation is obtained
by solving a polynomial of degree `q`. -/
theorem exists_pow_sub_linear_eq (hq : 2 ≤ q) (u v : Ω) :
    ∃ c : Ω, c ^ q - u * c = v := by
  let F : Ω[X] := X ^ q - C u * X - C v
  have hu : (C u * X : Ω[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le u 1
  have hlt : (C u * X : Ω[X]).natDegree < (X ^ q : Ω[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have hdeg : F.natDegree = q := by
    dsimp only [F]
    rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hpos : 0 < F.natDegree := by rw [hdeg]; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root F (natDegree_pos_iff_degree_pos.mp hpos).ne'
  refine ⟨c, sub_eq_zero.mp ?_⟩
  simpa only [IsRoot.def, F, eval_sub, eval_pow, eval_X, eval_mul, eval_C] using hc

/-- A nonzero scalar admits a nonzero constant term for its multiplicative
Frobenius equation. -/
theorem exists_nonzero_lang_constant (hq : 2 ≤ q) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ^ q) (u : Ω) (hu : u ≠ 0) :
    ∃ b : Ω, b ≠ 0 ∧ φ b = u * b := by
  have hn : 0 < q - 1 := by omega
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hb
    exact hu hb.symm
  refine ⟨b, hb0, ?_⟩
  calc
    φ b = b ^ q := hφ b
    _ = b ^ (q - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    _ = u * b := by rw [hb]

/-- Lift a prescribed constant `b` solving the constant equation through
every finite coefficient truncation. -/
theorem exists_lang_polynomial_of_constant (hq : 2 ≤ q) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ^ q) (a : Ω[X]) (b : Ω)
    (hb : φ b = a.coeff 0 * b) (r : ℕ) :
    ∃ s : Ω[X], s.coeff 0 = b ∧
      ∀ i < r + 1, (s.map φ).coeff i = (a * s).coeff i := by
  induction r with
  | zero =>
    refine ⟨C b, coeff_C_zero, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa only [coeff_map, mul_coeff_zero, coeff_C_zero] using hb
  | succ r ih =>
    obtain ⟨s, hs0, hs⟩ := ih
    obtain ⟨c, hc⟩ := exists_pow_sub_linear_eq hq (a.coeff 0)
      ((a * s).coeff (r + 1) - φ (s.coeff (r + 1)))
    refine ⟨s + monomial (r + 1) c, ?_, ?_⟩
    · rw [coeff_add, coeff_monomial_succ, add_zero, hs0]
    · intro i hi
      rw [coeff_map, coeff_add, map_add, mul_add, coeff_add]
      by_cases heq : i = r + 1
      · subst i
        have htop : (a * monomial (r + 1) c).coeff (r + 1) = a.coeff 0 * c := by
          simpa only [Nat.zero_add] using coeff_mul_monomial a (r + 1) 0 c
        rw [coeff_monomial_same, htop, hφ c]
        linear_combination hc
      · have hlt : i < r + 1 := by omega
        have hlow : (a * monomial (r + 1) c).coeff i = 0 := by
          rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', ite_eq_right (not_le.mpr hlt)]
        rw [coeff_monomial_of_ne c heq, map_zero, add_zero, hlow, add_zero]
        simpa only [coeff_map] using hs i hlt

/-- The unipotent case admits the normalized solution with constant one. -/
theorem exists_lang_polynomial_constant_one (hq : 2 ≤ q) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ^ q) (a : Ω[X]) (ha : a.coeff 0 = 1) (r : ℕ) :
    ∃ s : Ω[X], s.coeff 0 = 1 ∧
      ∀ i < r + 1, (s.map φ).coeff i = (a * s).coeff i :=
  exists_lang_polynomial_of_constant hq φ hφ a 1 (by rw [map_one, ha, one_mul]) r

/-- For any invertible constant coefficient, the finite jet has an
invertible solution for the multiplicative Frobenius equation. -/
theorem exists_lang_polynomial_nonzero_constant (hq : 2 ≤ q) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ^ q) (a : Ω[X]) (ha : a.coeff 0 ≠ 0) (r : ℕ) :
    ∃ s : Ω[X], s.coeff 0 ≠ 0 ∧
      ∀ i < r + 1, (s.map φ).coeff i = (a * s).coeff i := by
  obtain ⟨b, hb0, hb⟩ := exists_nonzero_lang_constant hq φ hφ (a.coeff 0) ha
  obtain ⟨s, hs0, hs⟩ := exists_lang_polynomial_of_constant hq φ hφ a b hb r
  exact ⟨s, fun h => hb0 (hs0.symm.trans h), hs⟩

end HereditaryAtomicity.PrimeCounterexample
