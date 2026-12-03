import HereditaryAtomicity.PrimeCounterexample.PrescribedCoefficients
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Ordinary fibre coefficient classes and degree choices

The free coefficients of each ordinary fibre polynomial are exactly a consecutive
string in its prescribed class. A prime degree meeting the uniform counting
bound can be chosen after the interpolation bound and twist set are fixed.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

/-- For a zero leading window, the free coefficients in a Hsu class form a
single consecutive string. The string starts just above the prescribed residue
polynomial modulo `X^h`. -/
theorem monic_matching_iff_free_coefficients
    {N l h b : ℕ} (hfit : h + b ≤ N) (hwidth : l = N - (h + b)) (low : k[X]) (hlow : low.natDegree < h)
    (f : k[X]) :
    f.Monic ∧ f.natDegree = N ∧ MatchesCoefficients N (fun _ : Fin l => 0)
        (fun i : Fin h => low.coeff i) f ↔
      ∃ c : Fin b → k, f = X ^ N + X ^ h * ofFn b c + low := by
  classical
  have hN : 0 < N := by omega
  have htop {i : ℕ} (hi : i < N) (hhi : h + b ≤ i)
      (hm : MatchesCoefficients N (fun _ : Fin l => (0 : k))
        (fun j : Fin h => low.coeff j) f) : f.coeff i = 0 := by
    have H := hm.1 ⟨N - (i + 1), by omega⟩
    simpa only [show N - (N - (i + 1) + 1) = i by omega] using H
  constructor
  · rintro ⟨hm, hd, hw⟩
    let c : Fin b → k := fun j => f.coeff (h + j.val)
    refine ⟨c, ?_⟩
    ext i
    simp only [coeff_add, coeff_X_pow, coeff_X_pow_mul']
    by_cases hil : i < h
    · have hzero : i ≠ N := by omega
      simpa [hzero, Nat.not_le_of_gt hil] using hw.2 ⟨i, hil⟩
    have hii : h ≤ i := by omega
    have hlo : low.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [ite_eq_left hii, hlo, add_zero]
    by_cases hi : i < h + b
    · have hslot : i - h < b := by omega
      simp [ofFn_coeff_eq_val_of_lt c hslot, c, show h + (i - h) = i by omega,
        show i ≠ N by omega]
    have htail := ofFn_coeff_eq_zero_of_ge c (show b ≤ i - h by omega)
    rw [htail, add_zero]
    split_ifs with heq
    · subst i
      simpa only [hd] using hm.coeff_natDegree
    · by_cases hin : i < N
      · exact htop hin (by omega) hw
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨c, rfl⟩
    have hmid : (X ^ h * ofFn b c).natDegree < N := by
      cases b with
      | zero => simpa using hN
      | succ b =>
        have hc := ofFn_natDegree_lt (Nat.succ_pos b) c
        apply natDegree_mul_le.trans_lt
        rw [natDegree_X_pow]
        exact (Nat.add_lt_add_left hc h).trans_le hfit
    have hfull := ((isMonicOfDegree_X_pow k N).add_right hmid).add_right
      (show low.natDegree < N by omega)
    refine ⟨hfull.monic, hfull.natDegree_eq, ?_, ?_⟩
    · intro j
      have hj := j.isLt
      let i := N - (j.val + 1)
      have hi : i < N := by dsimp [i]; omega
      have hstart : h ≤ i := by dsimp [i]; omega
      have htail : b ≤ i - h := by dsimp [i]; omega
      change (X ^ N + X ^ h * ofFn b c + low).coeff i = 0
      simp [coeff_X_pow, hi.ne, coeff_X_pow_mul', hstart,
        ofFn_coeff_eq_zero_of_ge c htail, coeff_eq_zero_of_natDegree_lt (by omega : low.natDegree < i)]
    · intro j
      have hj := j.isLt
      have hi : j.val ≠ N := by omega
      simp [coeff_X_pow, hi, coeff_X_pow_mul', Nat.not_le_of_gt hj]

/-- Equality of two endpoint-zero fibre polynomials recovers every prescribed slot. -/
theorem endpoint_zero_fibre_coefficients_injective (n b : ℕ) :
    Function.Injective (fun c : Fin b → k =>
      OrdinaryPresentation.endpointZeroPolynomial 0 (1 + X * ofFn b c) n) := by
  intro c c' heq
  apply injective_ofFn b
  simpa [OrdinaryPresentation.endpointZeroPolynomial, mul_right_inj' (X_ne_zero : (X : k[X]) ≠ 0)]
    using heq

/-- Equality of two degree-`m+n` eliminants recovers the same slots. -/
theorem nonzero_fibre_coefficients_injective (e : k) (m n b : ℕ) :
    Function.Injective (fun c : Fin b → k =>
      OrdinaryPresentation.ratioEliminant e 0 (1 + X * ofFn b c) m n) := by
  intro c c' heq
  apply injective_ofFn b
  simpa [OrdinaryPresentation.ratioEliminant, mul_right_inj' (X_ne_zero : (X : k[X]) ≠ 0),
    mul_right_inj' (pow_ne_zero m (X_ne_zero : (X : k[X]) ≠ 0))] using heq

variable [Fintype k]

/-- Restrict the free-coefficient parametrization to monic irreducibles. -/
theorem mem_prescribedIrreducibles_iff_free_coefficients
    {N l h b : ℕ} (hfit : h + b ≤ N) (hwidth : l = N - (h + b)) (low : k[X])
    (hlow : low.natDegree < h) (f : k[X]) :
    f ∈ prescribedIrreducibles N (fun _ : Fin l => 0) (fun i : Fin h => low.coeff i) ↔
      Irreducible f ∧ ∃ c : Fin b → k, f = X ^ N + X ^ h * ofFn b c + low := by
  rw [mem_prescribedIrreducibles, ← monic_matching_iff_free_coefficients hfit hwidth low hlow]
  tauto

/-- At a zero of the old endpoint, the degree-`n` Hsu class is precisely the
nonzero-ratio part of the ordinary fibre. -/
theorem mem_endpoint_zero_fibre_class {n b : ℕ} (hb : b < n) (f : k[X]) :
    f ∈ prescribedIrreducibles n (fun _ : Fin (n - 1 - b) => 0)
        (fun _ : Fin 1 => (1 : k)) ↔
      Irreducible f ∧ ∃ c : Fin b → k,
        f = OrdinaryPresentation.endpointZeroPolynomial 0 (1 + X * ofFn b c) n := by
  have heq := mem_prescribedIrreducibles_iff_free_coefficients (N := n) (h := 1) (b := b)
    (by omega) (l := n - 1 - b) (by omega) (1 : k[X]) (by simp) f
  have hbot : (fun j : Fin 1 => (1 : k[X]).coeff j) = (fun _ : Fin 1 => (1 : k)) := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    simp
  simpa only [hbot, pow_one,
    OrdinaryPresentation.endpointZeroPolynomial, map_zero, sub_zero, add_assoc,
    add_comm, add_left_comm] using heq

/-- At a nonzero old endpoint, the free slots occur immediately above the
coefficient of `X^m` in the degree-`m+n` ratio eliminant. -/
theorem mem_nonzero_fibre_class {m n b : ℕ} (hb : b < n) (e : k) (f : k[X]) :
    f ∈ prescribedIrreducibles (m + n) (fun _ : Fin (n - 1 - b) => 0)
        (fun j : Fin (m + 1) => ((X ^ m + C (e ^ m) : k[X]).coeff j)) ↔
      Irreducible f ∧ ∃ c : Fin b → k,
        f = OrdinaryPresentation.ratioEliminant e 0 (1 + X * ofFn b c) m n := by
  have hlow : (X ^ m + C (e ^ m) : k[X]).natDegree < m + 1 := by
    apply (natDegree_add_le _ _).trans_lt
    simp
  have heq := mem_prescribedIrreducibles_iff_free_coefficients (N := m+n) (h := m+1) (b := b)
    (by omega) (l := n - 1 - b) (by omega) (X ^ m + C (e ^ m)) hlow f
  simpa only [OrdinaryPresentation.ratioEliminant, map_zero, sub_zero, mul_add, mul_one,
    pow_succ (X : k[X]) m, mul_assoc, add_assoc, add_comm, add_left_comm] using heq

/-- The cutoff `n-ceil((m+n)/32)` leaves enough coefficients free to apply the
prescribed-coefficient bound and its twist-exclusion comparison in both fibres. -/
theorem ordinary_fibre_coefficient_window {m n : ℕ}
    (hm : 0 < m) (hsize : 32 * (m + 1) ≤ m + n) :
    let b := n - ((m + n + 31) / 32)
    let l := n - 1 - b
    0 < b ∧ b < n ∧ 20 ≤ n ∧ 16 * (l + (m+1)) ≤ m + n ∧
      4 * (l + (m+1)) ≤ n ∧ n - l - 1 = b ∧ (m + n) - l - (m + 1) = b := by
  dsimp only
  omega

open Filter


/-- The prime degree of the ordinary step can meet all four stage bounds simultaneously. -/
theorem exists_pristine_round_prime (p i m P : ℕ) (twists σ : ℝ) :
    ∃ M : ℕ, M.Prime ∧ M ≠ p ∧ m * P < M ∧ 2 ^ (i + 3) * m < M ∧
      32 * (m + 1) ≤ M ∧
      (4 : ℝ) * (M : ℝ) ^ 2 * twists * σ < (2 : ℝ) ^ (13 * (M : ℝ) / 32) := by
  have hslope : 0 < Real.log 2 * 13 / 32 := by positivity
  have hlim := (tendsto_exp_mul_div_rpow_atTop 2 _ hslope).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (4 * twists * σ))
  obtain ⟨M, hM, hprime⟩ :=
    Nat.exists_infinite_primes (B + p + m * P + 2 ^ (i + 3) * m + 32 * (m + 1) + 1)
  refine ⟨M, hprime, by omega, by omega, by omega, by omega, ?_⟩
  have hpos : (0 : ℝ) < M := by exact_mod_cast hprime.pos
  have hgrowth := hB M (by omega)
  change 4 * twists * σ < Real.exp (Real.log 2 * 13 / 32 * M) / (M : ℝ) ^ (2 : ℝ)
    at hgrowth
  rw [Real.rpow_two, lt_div_iff₀ (sq_pos_of_pos hpos)] at hgrowth
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = 4 * twists * σ * (M : ℝ) ^ 2 := by ring
    _ < Real.exp (Real.log 2 * 13 / 32 * M) := hgrowth
    _ = _ := congrArg Real.exp (by ring)

/-- Choose a large pole order prime to the characteristic. -/
theorem exists_pristine_pole_order {p : ℕ} (hp : p.Prime) (i : ℕ) (Θ : ℝ) :
    ∃ m : ℕ, i ≤ m ∧ ¬ p ∣ m ∧ (32 : ℝ) * Θ ≤ 7 * (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (32 * Θ)
  let N := max i n
  have hN : N ≤ p * N := Nat.le_mul_of_pos_left _ hp.pos
  have hi : i ≤ N := le_max_left _ _
  have hnN : n ≤ N := le_max_right _ _
  refine ⟨p * N + 1, by omega, ?_, ?_⟩
  · exact fun h => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_mul_right p N)).mp h)
  · have hnm : n ≤ p * N + 1 := by omega
    have hcast : (n : ℝ) ≤ ((p * N + 1 : ℕ) : ℝ) := by exact_mod_cast hnm
    linarith [show (0 : ℝ) ≤ n by positivity]

end HereditaryAtomicity.PrimeCounterexample
