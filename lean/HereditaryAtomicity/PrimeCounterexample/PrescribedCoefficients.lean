import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hsu's prescribed-coefficient estimate

For the modulus `X^h`, Hsu's Corollary 2.5 has an explicit lower bound on
the number of irreducibles in a Hayes class. The counting inequality itself
is an input. Here its error term is absorbed uniformly over fields of size at
least two as soon as the prescribed coefficients occupy at most a quarter of
the available degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample

private theorem linear_le_two_pow {s : ℕ} (hs : 5 ≤ s) : 2 * (s + 3) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    omega

private theorem hsu_error_le_half {q : ℝ} (hq : 2 ≤ q) {N s : ℕ}
    (hN : 20 ≤ N) (hs : 4 * s ≤ N) :
    (s + 3 : ℝ) * q ^ ((N : ℝ) / 2 + s) ≤ q ^ N / 2 := by
  let k := max 5 s
  have hsk : s ≤ k := le_max_right _ _
  have h5k : 5 ≤ k := le_max_left _ _
  have hquarter : 4 * k ≤ N := by dsimp [k]; omega
  have hk : (k : ℝ) ≤ (N : ℝ) / 2 - s := by
    have h₁ : (4 : ℝ) * k ≤ N := by exact_mod_cast hquarter
    have h₂ : (s : ℝ) ≤ k := by exact_mod_cast hsk
    linarith
  have hlinear : (2 : ℝ) * (s + 3) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 * (s + 3) ≤ 2 ^ k from
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsk _)).trans (linear_le_two_pow h5k))
  have hgrowth : (2 : ℝ) * (s + 3) ≤ q ^ ((N : ℝ) / 2 - s) :=
    calc
      _ ≤ (2 : ℝ) ^ k := hlinear
      _ ≤ q ^ k := pow_le_pow_left₀ (by norm_num) hq _
      _ = q ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hk
  have hprod : q ^ ((N : ℝ) / 2 - s) * q ^ ((N : ℝ) / 2 + s) = q ^ N := by
    rw [← Real.rpow_add (by linarith : 0 < q)]
    rw [show (N : ℝ) / 2 - s + ((N : ℝ) / 2 + s) = N by ring, Real.rpow_natCast]
  have h := mul_le_mul_of_nonneg_right hgrowth
    (Real.rpow_nonneg (by linarith : 0 ≤ q) ((N : ℝ) / 2 + s))
  rw [hprod] at h
  linarith

/-- The explicit lower bound for a class with `l` prescribed leading coefficients
below the monic term and `h` prescribed coefficients at zero. The argument
`hsu` is Hsu's Corollary 2.5 specialized to an invertible residue class modulo
`X^h`. Its group of units has cardinality `q^(h-1)*(q-1)`. -/
theorem prescribed_count_lower_bound {q N l h count : ℕ}
    (hq : 2 ≤ q) (hN : 20 ≤ N) (hh : 1 ≤ h) (hwindow : 4 * (l + h) ≤ N)
    (hsu :
      ((q : ℝ) ^ N - (l + 3 + h : ℝ) * (q : ℝ) ^ ((N : ℝ) / 2 + l + h)) /
        ((q : ℝ) ^ l * ((q : ℝ) ^ (h - 1) * (q - 1)) * N) ≤ count) :
    (q : ℝ) ^ (N - l - h) / (2 * N) ≤ count := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall := hsu_error_le_half hq' hN hwindow
  push_cast at hsmall
  have herror : (l + 3 + h : ℝ) * (q : ℝ) ^ ((N : ℝ) / 2 + l + h) ≤ (q : ℝ) ^ N / 2 := by
    simpa only [add_comm, add_left_comm, add_assoc] using hsmall
  have hgroupPos : 0 < (q : ℝ) ^ (h - 1) * ((q : ℝ) - 1) :=
    mul_pos (pow_pos hqpos _) (by linarith)
  have hgroup : (q : ℝ) ^ (h - 1) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ h := calc
    _ ≤ (q : ℝ) ^ (h - 1) * q := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (q : ℝ) ^ h := by rw [← pow_succ, Nat.sub_add_cancel hh]
  have hden := mul_pos (mul_pos (pow_pos hqpos l) hgroupPos) hNpos
  have hnum := (div_le_iff₀ hden).mp hsu
  have hmain : (q : ℝ) ^ N / 2 ≤ (count : ℝ) * ((q : ℝ) ^ l * (q : ℝ) ^ h * N) := calc
    _ ≤ (q : ℝ) ^ N - (l + 3 + h : ℝ) * (q : ℝ) ^ ((N : ℝ) / 2 + l + h) := by linarith
    _ ≤ _ := hnum.trans (by gcongr)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
  apply le_of_mul_le_mul_right (a := (q : ℝ) ^ l * (q : ℝ) ^ h) _ (by positivity)
  have hid : (q : ℝ) ^ (N - l - h) * ((q : ℝ) ^ l * (q : ℝ) ^ h) = (q : ℝ) ^ N := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hid]
  linarith

open Polynomial

variable {k : Type*} [Field k]

/-- The entries of `top` run down from the coefficient just below the monic
term, and the entries of `bottom` run up from the constant term. -/
def MatchesCoefficients (N : ℕ) {l h : ℕ} (top : Fin l → k) (bottom : Fin h → k)
    (f : k[X]) : Prop :=
  (∀ j : Fin l, f.coeff (N - (j.val + 1)) = top j) ∧
    ∀ j : Fin h, f.coeff j = bottom j

/-- A compatible pair of coefficient windows has a monic representative of the
required degree, even before imposing irreducibility. -/
theorem exists_monic_matching_coefficients {N l h : ℕ} (hfit : l + h ≤ N)
    (top : Fin l → k) (bottom : Fin h → k) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = N ∧ MatchesCoefficients N top bottom f := by
  classical
  let coeffs : Fin (N + 1) → k := fun i =>
    if i.val = N then 1 else if hb : i.val < h then bottom ⟨i.val, hb⟩
    else if ht : N - (i.val + 1) < l then top ⟨N - (i.val + 1), ht⟩ else 0
  let f := ofFn (N + 1) coeffs
  have hleading : f.coeff N = 1 := by simp [f, coeffs]
  have hdegree : f.natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.le_add_left 1 N) coeffs))
      (hleading.trans_ne one_ne_zero)
  refine ⟨f, ?_, hdegree, ?_, ?_⟩
  · change f.leadingCoeff = 1
    simpa only [← coeff_natDegree, hdegree] using hleading
  · intro j
    have hj := j.isLt
    have hindex : N - (j.val + 1) < N := by omega
    have hbottom : ¬ N - (j.val + 1) < h := by omega
    have hreverse : N - (N - (j.val + 1) + 1) = j.val := by omega
    simp [f, ofFn_coeff_eq_val_of_lt coeffs (Nat.lt_succ_of_lt hindex), coeffs,
      hindex.ne, hbottom, hreverse]
  · intro j
    have hj := j.isLt
    have hindex : j.val < N := by omega
    simp [f, ofFn_coeff_eq_val_of_lt coeffs (Nat.lt_succ_of_lt hindex), coeffs,
      hindex.ne]

variable [Fintype k]

/-- The actual monic irreducibles of degree `N` in the prescribed class. -/
noncomputable def prescribedIrreducibles (N : ℕ) {l h : ℕ} (top : Fin l → k)
    (bottom : Fin h → k) : Finset k[X] := by
  classical
  exact (Finset.univ.image (ofFn (R := k) (N + 1))).filter fun f =>
    f.Monic ∧ f.natDegree = N ∧ Irreducible f ∧ MatchesCoefficients N top bottom f

theorem mem_prescribedIrreducibles {N l h : ℕ} {top : Fin l → k} {bottom : Fin h → k}
    {f : k[X]} :
    f ∈ prescribedIrreducibles N top bottom ↔
      f.Monic ∧ f.natDegree = N ∧ Irreducible f ∧ MatchesCoefficients N top bottom f := by
  classical
  constructor
  · intro hf
    exact (Finset.mem_filter.mp hf).2
  · intro hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨toFn (N + 1) f, Finset.mem_univ _, ?_⟩, hf⟩
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa only [hf.2.1] using Nat.lt_succ_self N

/-- Hsu's Corollary 2.5 for degree-`N` monic representatives, the unit
residue classes modulo `X^h`, and `l` leading coefficients at infinity.
This is the outstanding number-theoretic input. -/
def HsuCoefficientEstimate (k : Type*) [Field k] [Fintype k] : Prop :=
  ∀ (N l h : ℕ), 0 < N → 0 < h → l + h ≤ N →
    ∀ f : k[X], f.Monic → f.natDegree = N → f.coeff 0 ≠ 0 →
      let q := (Fintype.card k : ℝ)
      (q ^ N - (l + 3 + h : ℝ) * q ^ ((N : ℝ) / 2 + l + h)) /
          (q ^ l * (q ^ (h - 1) * (q - 1)) * N) ≤
        ((prescribedIrreducibles N (fun j : Fin l => f.coeff (N - (j.val + 1)))
          (fun j : Fin h => f.coeff j)).card : ℝ)

/-- A uniform count of actual irreducibles for arbitrary compatible prescribed
windows, conditional on the estimate for individual Hayes classes. -/
theorem prescribedIrreducibles_card_lower_bound (hsu : HsuCoefficientEstimate k)
    {N l h : ℕ} (hN : 20 ≤ N) (hh : 0 < h) (hwindow : 4 * (l + h) ≤ N)
    (top : Fin l → k) (bottom : Fin h → k) (hunit : bottom ⟨0, hh⟩ ≠ 0) :
    (Fintype.card k : ℝ) ^ (N - l - h) / (2 * N) ≤
      (prescribedIrreducibles N top bottom).card := by
  have hfit : l + h ≤ N := by omega
  obtain ⟨f, hmonic, hdeg, htop, hbottom⟩ := exists_monic_matching_coefficients hfit top bottom
  have hzero : f.coeff 0 ≠ 0 := (hbottom ⟨0, hh⟩).trans_ne hunit
  have hbound := hsu N l h (by omega) hh hfit f hmonic hdeg hzero
  dsimp only at hbound
  rw [funext htop, funext hbottom] at hbound
  exact prescribed_count_lower_bound Fintype.one_lt_card hN hh hwindow hbound

/-- Finite exclusions leave a monic irreducible matching the prescribed
coefficients whenever their number is below the explicit count. -/
theorem exists_prescribedIrreducible_outside (hsu : HsuCoefficientEstimate k)
    {N l h : ℕ} (hN : 20 ≤ N) (hh : 0 < h) (hwindow : 4 * (l + h) ≤ N)
    (top : Fin l → k) (bottom : Fin h → k) (hunit : bottom ⟨0, hh⟩ ≠ 0)
    (excluded : Finset k[X])
    (hsmall : (excluded.card : ℝ) < (Fintype.card k : ℝ) ^ (N - l - h) / (2 * N)) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = N ∧ Irreducible f ∧
      MatchesCoefficients N top bottom f ∧ f ∉ excluded := by
  have hcard := hsmall.trans_le
    (prescribedIrreducibles_card_lower_bound hsu hN hh hwindow top bottom hunit)
  have hlt : excluded.card < (prescribedIrreducibles N top bottom).card := by
    exact_mod_cast hcard
  obtain ⟨f, hf, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hm, hd, hi, hw⟩ := mem_prescribedIrreducibles.mp hf
  exact ⟨f, hm, hd, hi, hw, hfree⟩

end HereditaryAtomicity.PrimeCounterexample
