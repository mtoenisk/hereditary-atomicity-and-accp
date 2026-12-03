import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-!
# Ordinary cover equations in characteristic two

The ordinary cover encodes old affine generators in distinct multiples of four, starting at
twelve. The presentation below indexes these slots by nonnegative integers.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover

open Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- The exponent assigned to one old coefficient. -/
def slotDegree (j : ℕ) : ℕ := 4 * (j + 3)

/-- The terms of the ordinary cover whose derivative vanishes in characteristic two. -/
noncomputable def evenPart (slots : Finset ℕ) (h : ℕ → R) (β : R) : R[X] :=
  C β * X ^ 2 + X ^ 4 + X ^ 8 + ∑ j ∈ slots, C (h j) * X ^ slotDegree j

/-- The polynomial Φ in the relation Φ(t) = e, with odd leading exponent 2ℓ + 1. -/
noncomputable def phi (slots : Finset ℕ) (h : ℕ → R) (β η α : R) (ℓ : ℕ) : R[X] :=
  X ^ (2 * ℓ + 1) + evenPart slots h β + C η * X ^ 3 + C α * X

variable (slots : Finset ℕ) (h : ℕ → R) (β η α : R) (ℓ : ℕ)

/-- Every coefficient of the encoding, including the fixed slots four and eight. -/
theorem coeff_phi (n : ℕ) :
    (phi slots h β η α ℓ).coeff n =
      (if n = 2 * ℓ + 1 then 1 else 0) +
        ((if n = 2 then β else 0) + (if n = 4 then 1 else 0) +
          (if n = 8 then 1 else 0) + ∑ j ∈ slots, if n = slotDegree j then h j else 0) +
        (if n = 3 then η else 0) + (if n = 1 then α else 0) := by
  simp only [phi, evenPart, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, finsetSum_coeff,
    coeff_C_mul_X]

theorem coeff_phi_zero : (phi slots h β η α ℓ).coeff 0 = 0 := by
  rw [coeff_phi]
  simp [slotDegree]

theorem coeff_phi_one (hℓ : 0 < ℓ) : (phi slots h β η α ℓ).coeff 1 = α := by
  rw [coeff_phi]
  have hslot (j : ℕ) : 1 ≠ slotDegree j := by unfold slotDegree; omega
  simp [Nat.ne_of_gt hℓ, hslot]

/-- The endpoint polynomial Φ/X satisfies its defining product identity over the base ring. -/
theorem X_mul_endpoint :
    X * (phi slots h β η α ℓ).divX = phi slots h β η α ℓ := by
  simpa only [coeff_phi_zero, C_0, add_zero] using (phi slots h β η α ℓ).X_mul_divX_add

/-- The value of the new endpoint on the zero sheet. -/
theorem endpoint_eval_zero (hℓ : 0 < ℓ) :
    (phi slots h β η α ℓ).divX.eval 0 = α := by
  rw [← coeff_zero_eq_eval_zero, coeff_divX]
  exact coeff_phi_one slots h β η α ℓ hℓ

/-- The polynomial remaining after cancellation of the leading terms in a scaled
comparison of two ordinary equations. The constant term records the old endpoint. -/
noncomputable def low (slots : Finset ℕ) (h : ℕ → R) (β η α e : R) : R[X] :=
  evenPart slots h β + C η * X ^ 3 + C α * X - C e

theorem cover_eq_X_pow_add_low (e : R) :
    phi slots h β η α ℓ - C e = X ^ (2 * ℓ + 1) + low slots h β η α e := by
  simp only [phi, low]
  abel

theorem coeff_low (e : R) (n : ℕ) :
    (low slots h β η α e).coeff n =
      ((if n = 2 then β else 0) + (if n = 4 then 1 else 0) +
        (if n = 8 then 1 else 0) + ∑ j ∈ slots, if n = slotDegree j then h j else 0) +
      (if n = 3 then η else 0) + (if n = 1 then α else 0) -
      (if n = 0 then e else 0) := by
  simp only [low, evenPart, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow,
    coeff_C_mul_X, finsetSum_coeff, coeff_C]

/-- The two distinguished coefficients used to determine the scaling of a root. -/
theorem coeff_low_markers (e : R) :
    (low slots h β η α e).coeff 4 = 1 ∧ (low slots h β η α e).coeff 8 = 1 := by
  have h4 (j : ℕ) : 4 ≠ slotDegree j := by unfold slotDegree; omega
  have h8 (j : ℕ) : 8 ≠ slotDegree j := by unfold slotDegree; omega
  simp [coeff_low, h4, h8]

/-- Each old generator is recovered as a coefficient at its allocated exponent. -/
theorem coeff_low_slot (e : R) {i : ℕ} (hi : i ∈ slots) :
    (low slots h β η α e).coeff (slotDegree i) = h i := by
  have hlarge : 12 ≤ slotDegree i := by unfold slotDegree; omega
  have hinj (j : ℕ) : slotDegree i = slotDegree j ↔ i = j := by unfold slotDegree; omega
  simp only [coeff_low, hinj, ite_eq_right (show slotDegree i ≠ 2 by omega),
    ite_eq_right (show slotDegree i ≠ 4 by omega), ite_eq_right (show slotDegree i ≠ 8 by omega),
    ite_eq_right (show slotDegree i ≠ 3 by omega), ite_eq_right (show slotDegree i ≠ 1 by omega),
    ite_eq_right (show slotDegree i ≠ 0 by omega), zero_add, add_zero, sub_zero]
  simp [hi]

/-- A single degree bound applies to all old generators and to all constant extensions. -/
theorem natDegree_low_le (e : R) (H : ℕ) (h8 : 8 ≤ H)
    (hslots : ∀ j ∈ slots, slotDegree j ≤ H) : (low slots h β η α e).natDegree ≤ H := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hs : (∑ j ∈ slots, if n = slotDegree j then h j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => ite_eq_right (by have := hslots j hj; omega)
  simp only [coeff_low, hs, ite_eq_right (show n ≠ 2 by omega), ite_eq_right (show n ≠ 4 by omega),
    ite_eq_right (show n ≠ 8 by omega), ite_eq_right (show n ≠ 3 by omega),
    ite_eq_right (show n ≠ 1 by omega), ite_eq_right (show n ≠ 0 by omega), add_zero, sub_zero]

/-- The scalar polynomial on the right hand side of the cotangent identity after
choosing coordinates for old differentials in a one-dimensional cotangent space. -/
noncomputable def differentialTest (slots : Finset ℕ) (h dh : ℕ → R) (β e de W dW : R) :
    R[X] :=
  C dW * (C e + evenPart slots h β) +
    C W * (C de + ∑ j ∈ slots, C (dh j) * X ^ slotDegree j)

private theorem coeff_differentialTest (dh : ℕ → R) (e de W dW : R) (n : ℕ) :
    (differentialTest slots h dh β e de W dW).coeff n =
      dW * ((if n = 0 then e else 0) + ((if n = 2 then β else 0) +
        (if n = 4 then 1 else 0) + (if n = 8 then 1 else 0) +
        ∑ j ∈ slots, if n = slotDegree j then h j else 0)) +
      W * ((if n = 0 then de else 0) +
        ∑ j ∈ slots, if n = slotDegree j then dh j else 0) := by
  simp only [differentialTest, evenPart, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow,
    finsetSum_coeff, mul_ite, mul_one, mul_zero]

theorem natDegree_differentialTest_le (dh : ℕ → R) (e de W dW : R) (H : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H) :
    (differentialTest slots h dh β e de W dW).natDegree ≤ H := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hs (a : ℕ → R) : (∑ j ∈ slots, if n = slotDegree j then a j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => ite_eq_right (by have := hslots j hj; omega)
  simp only [coeff_differentialTest, hs, ite_eq_right (show n ≠ 2 by omega),
    ite_eq_right (show n ≠ 4 by omega), ite_eq_right (show n ≠ 8 by omega),
    ite_eq_right (show n ≠ 0 by omega), add_zero, mul_zero]

/-- Either the quadratic coefficient detects dW, or an old generator detects W·dhᵢ. -/
theorem differentialTest_ne_zero [IsDomain R] (dh : ℕ → R) (e de W dW : R)
    (hβ : β ≠ 0) (hW : W ≠ 0) (hgen : ∃ i ∈ slots, dh i ≠ 0) :
    differentialTest slots h dh β e de W dW ≠ 0 := by
  intro hzero
  by_cases hd : dW = 0
  · obtain ⟨i, hi, hdi⟩ := hgen
    have hlarge : 12 ≤ slotDegree i := by unfold slotDegree; omega
    have hinj (j : ℕ) : slotDegree i = slotDegree j ↔ i = j := by unfold slotDegree; omega
    have heq := congrArg (fun P : R[X] => P.coeff (slotDegree i)) hzero
    simp [coeff_differentialTest, hd, hinj, hi, show slotDegree i ≠ 0 by omega, hW, hdi] at heq
  · have hslot (j : ℕ) : 2 ≠ slotDegree j := by unfold slotDegree; omega
    have heq := congrArg (fun P : R[X] => P.coeff 2) hzero
    simp [coeff_differentialTest, hslot, hd, hβ] at heq

/-- A root of sufficiently high degree cannot annihilate the cotangent test,
both over the old function field and over a protected residue field. -/
theorem aeval_differentialTest_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h dh : ℕ → K) (β e de W dW : K) (H : ℕ) (t : L)
    (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H)
    (hβ : β ≠ 0) (hW : W ≠ 0) (hgen : ∃ i ∈ slots, dh i ≠ 0)
    (ht : H < (minpoly K t).natDegree) :
    aeval t (differentialTest slots h dh β e de W dW) ≠ 0 := by
  intro hz
  have hdiv := minpoly.dvd K t hz
  have hdeg := natDegree_le_of_dvd hdiv
    (differentialTest_ne_zero slots h β dh e de W dW hβ hW hgen)
  exact ht.not_ge (hdeg.trans (natDegree_differentialTest_le slots h β dh e de W dW H h8 hslots))

section Presentation

variable (e : R)

/-- The actual monogenic affine presentation after adjoining the three constants. -/
abbrev Stage := AdjoinRoot (phi slots h β η α ℓ - C e)

/-- The exact endpoint recurrence inside the quotient by Φ − e. -/
theorem endpoint_recurrence :
    algebraMap R (Stage slots h β η α ℓ e) e =
      AdjoinRoot.root (phi slots h β η α ℓ - C e) *
        AdjoinRoot.mk (phi slots h β η α ℓ - C e) (phi slots h β η α ℓ).divX := by
  let P := phi slots h β η α ℓ
  change AdjoinRoot.mk (P - C e) (C e) =
    AdjoinRoot.mk (P - C e) X * AdjoinRoot.mk (P - C e) P.divX
  rw [← map_mul, X_mul_endpoint]
  exact (sub_eq_zero.mp (by simpa only [map_sub] using (AdjoinRoot.mk_self (f := P - C e)))).symm

/-- The defining polynomial is monic of the chosen odd degree. -/
theorem cover_isMonicOfDegree [Nontrivial R] (H : ℕ) (h8 : 8 ≤ H)
    (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (hM : H < 2 * ℓ + 1) :
    (phi slots h β η α ℓ - C e).IsMonicOfDegree (2 * ℓ + 1) := by
  rw [cover_eq_X_pow_add_low]
  exact (isMonicOfDegree_X_pow R _).add_right
    ((natDegree_low_le slots h β η α e H h8 hslots).trans_lt hM)

/-- The actual affine presentation has a free module basis of the prescribed size. -/
noncomputable def stageBasis [Nontrivial R] (H : ℕ) (h8 : 8 ≤ H)
    (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (hM : H < 2 * ℓ + 1) :
    Module.Basis (Fin (2 * ℓ + 1)) R (Stage slots h β η α ℓ e) :=
  let monic := cover_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM
  (AdjoinRoot.powerBasisAux' monic.monic).reindex (finCongr monic.natDegree_eq)

end Presentation

section CharacteristicTwo

variable [CharP R 2]

private theorem two_zero : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2

private theorem four_zero : (4 : R) = 0 := by
  linear_combination (2 : R) * two_zero (R := R)

private theorem eight_zero : (8 : R) = 0 := by
  linear_combination (4 : R) * two_zero (R := R)

theorem derivative_evenPart : (evenPart slots h β).derivative = 0 := by
  simp only [evenPart, derivative_add, derivative_sum, derivative_C_mul_X_pow,
    derivative_X_pow, slotDegree, Nat.cast_mul, Nat.cast_ofNat, four_zero (R := R),
    two_zero (R := R), eight_zero (R := R), mul_zero, zero_mul, C_0, add_zero,
    Finset.sum_const_zero]

/-- Φ' = X^(M−1) + η X² + α. -/
theorem derivative_phi : (phi slots h β η α ℓ).derivative =
    X ^ (2 * ℓ) + C η * X ^ 2 + C α := by
  simp [phi, derivative_evenPart, two_zero (R := R)]

private theorem add_self_zero (x : R) : x + x = 0 := by
  rw [← two_mul, two_zero, zero_mul]

/-- At any root of the ordinary equation, multiplying the derivative by the
root removes the highest term from the recovery calculation. -/
theorem root_mul_derivative {e t : R} (ht : (phi slots h β η α ℓ).eval t = e) :
    t * (phi slots h β η α ℓ).derivative.eval t = e + (evenPart slots h β).eval t := by
  rw [← ht, derivative_phi]
  simp only [phi, eval_add, eval_mul, eval_pow, eval_C, eval_X, pow_succ t (2 * ℓ)]
  linear_combination -add_self_zero ((evenPart slots h β).eval t)

section Differentials

variable {k N : Type*} [CommRing k] [Algebra k R] [AddCommGroup N] [Module R N]
    [Module k N] (D : Derivation k R N)

omit [CharP R 2] in
private theorem deriv_pow_of_cast_zero (t : R) (n : ℕ) (hn : (n : R) = 0) :
    D (t ^ n) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, hn, zero_smul]

omit [CharP R 2] in
private theorem deriv_pow_of_cast_one (t : R) (n : ℕ) (hn : (n : R) = 1) :
    D (t ^ n) = t ^ (n-1) • D t := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, hn, one_smul]

/-- The differential of the even part records precisely the differentials of
the old generators, including after evaluation in an affine cotangent space. -/
theorem deriv_evenPart_eval (hβ : D β = 0) (t : R) :
    D ((evenPart slots h β).eval t) = ∑ j ∈ slots, t ^ slotDegree j • D (h j) := by
  have hslot (j : ℕ) : ((slotDegree j : ℕ) : R) = 0 := by
    simp only [slotDegree, Nat.cast_mul, Nat.cast_ofNat, four_zero (R := R), zero_mul]
  simp only [evenPart, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_finsetSum,
    map_add, map_sum, D.leibniz, hβ, deriv_pow_of_cast_zero D t 2 (two_zero (R := R)),
    deriv_pow_of_cast_zero D t 4 (four_zero (R := R)),
    deriv_pow_of_cast_zero D t 8 (eight_zero (R := R)),
    fun j => deriv_pow_of_cast_zero D t (slotDegree j) (hslot j), smul_zero, zero_add,
    add_zero]

/-- Chain rule for the ordinary cover, separating the old coefficients from
the variation of the new coordinate. -/
theorem deriv_phi_eval (hβ : D β = 0) (hη : D η = 0) (hα : D α = 0) (t : R) :
    D ((phi slots h β η α ℓ).eval t) =
      (∑ j ∈ slots, t ^ slotDegree j • D (h j)) + (phi slots h β η α ℓ).derivative.eval t • D t := by
  have hM : ((2 * ℓ + 1 : ℕ) : R) = 1 := by simp [two_zero (R := R)]
  have h3 : ((3 : ℕ) : R) = 1 := by
    norm_cast
    linear_combination two_zero (R := R)
  rw [derivative_phi]
  simp only [phi, eval_add, eval_mul, eval_pow, eval_C, eval_X, map_add, D.leibniz,
    deriv_pow_of_cast_one D t (2 * ℓ + 1) hM, deriv_pow_of_cast_one D t 3 h3,
    deriv_evenPart_eval slots h β D hβ, hη, hα, smul_zero, add_zero, add_smul, mul_smul,
    Nat.add_sub_cancel, Nat.reduceSub]
  abel

/-- The cotangent identity for the ordinary cover used to detect the differential of a product.
It is valid for arbitrary differential modules, including fibres. -/
theorem deriv_mul_root (hβ : D β = 0) (hη : D η = 0) (hα : D α = 0) {e t : R}
    (ht : (phi slots h β η α ℓ).eval t = e) (W : R) :
    (phi slots h β η α ℓ).derivative.eval t • D (W * t) =
      (e + (evenPart slots h β).eval t) • D W +
        W • (D e + ∑ j ∈ slots, t ^ slotDegree j • D (h j)) := by
  have hdouble (n : N) : n + n = 0 := by
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat, two_zero, zero_smul]
  have he := deriv_phi_eval slots h β η α ℓ D hβ hη hα t
  rw [ht] at he
  rw [D.leibniz, smul_add, ← root_mul_derivative slots h β η α ℓ ht, he,
    add_right_comm (∑ j ∈ slots, t ^ slotDegree j • D (h j)), hdouble, zero_add,
    mul_smul, smul_comm W, smul_comm t]
  abel

/-- A high-degree coordinate has nonzero product differential when the old
differentials take values in the old field in the chosen trivialization. -/
theorem deriv_mul_root_ne_zero {k K L : Type*} [CommRing k] [Field K] [Field L]
    [CharP L 2] [Algebra K L] [Algebra k L] (D : Derivation k L L)
    (h dh : ℕ → K) (β η α e de W dW : K) (H : ℕ) (t : L)
    (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H)
    (hβ : β ≠ 0) (hW : W ≠ 0) (hgen : ∃ i ∈ slots, dh i ≠ 0)
    (hdegree : H < (minpoly K t).natDegree)
    (hβc : D (algebraMap K L β) = 0) (hηc : D (algebraMap K L η) = 0)
    (hαc : D (algebraMap K L α) = 0) (he : D (algebraMap K L e) = algebraMap K L de)
    (hdW : D (algebraMap K L W) = algebraMap K L dW)
    (hdh : ∀ j ∈ slots, D (algebraMap K L (h j)) = algebraMap K L (dh j))
    (ht : aeval t (phi slots h β η α ℓ) = algebraMap K L e) :
    D (algebraMap K L W * t) ≠ 0 := by
  let ι := algebraMap K L
  have hroot : (phi slots (fun j => ι (h j)) (ι β) (ι η) (ι α) ℓ).eval t = ι e := by
    simpa [phi, evenPart, ι, eval_finsetSum] using ht
  have hid := deriv_mul_root slots (fun j => ι (h j)) (ι β) (ι η) (ι α) ℓ D
    hβc hηc hαc hroot (ι W)
  have hdh' : (∑ j ∈ slots, t ^ slotDegree j * D (ι (h j))) =
      ∑ j ∈ slots, t ^ slotDegree j * ι (dh j) :=
    Finset.sum_congr rfl fun j hj => congrArg _ (hdh j hj)
  intro hzero
  apply aeval_differentialTest_ne_zero slots h dh β e de W dW H t h8 hslots hβ hW hgen hdegree
  change D (ι W * t) = 0 at hzero
  simp only [smul_eq_mul, hzero, mul_zero, ι, hdW, he] at hid
  simp only [ι] at hdh'
  rw [hdh'] at hid
  simp only [evenPart, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_C, eval_X] at hid
  simpa only [differentialTest, evenPart, map_add, map_mul, map_sum, map_pow, aeval_C, aeval_X,
    mul_comm] using hid.symm

end Differentials

end CharacteristicTwo

/-- The single-side Newton valuation formula, expressed without fractional powers in
the value group. The coefficient inequality is the strict inequality above the
line from the endpoint to the leading term, after clearing its denominator. -/
theorem root_value_pow_eq_of_single_side
    {R Γ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (s : Finset ι) (a : ι → R) (n : ι → ℕ)
    {M : ℕ} {e t : R} (he : 0 < v e)
    (hn : ∀ i ∈ s, n i < M)
    (ha : ∀ i ∈ s, v (a i) ^ M < v e ^ (M - n i))
    (ht : e = t ^ M + ∑ i ∈ s, a i * t ^ n i) :
    v t ^ M = v e := by
  let B := max (v t ^ M) (v e)
  have heB : v e ≤ B := le_max_right _ _
  have htB : v t ^ M ≤ B := le_max_left _ _
  have hB : 0 < B := he.trans_le heB
  have hrest : v (∑ i ∈ s, a i * t ^ n i) < B := by
    apply v.map_sum_lt' hB
    intro i hi
    rw [v.map_mul, v.map_pow]
    apply lt_of_pow_lt_pow_left₀ M hB.le
    have haB := (ha i hi).trans_le (pow_le_pow_left₀ he.le heB _)
    calc
      (v (a i) * v t ^ n i) ^ M = v (a i) ^ M * (v t ^ M) ^ n i := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (n i) M, pow_mul]
      _ ≤ v (a i) ^ M * B ^ n i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le htB _) zero_le
      _ < B ^ (M - n i) * B ^ n i :=
        mul_lt_mul_of_pos_right haB (pow_pos hB _)
      _ = B ^ M := by rw [← pow_add, Nat.sub_add_cancel (hn i hi).le]
  rcases lt_trichotomy (v t ^ M) (v e) with hsmall | heq | hlarge
  · rw [show B = v e from max_eq_right hsmall.le] at hrest
    have hsmall' : v (t ^ M) < v e := by rwa [v.map_pow]
    exact ((v.map_add_lt hsmall' hrest).ne (congrArg v ht.symm)).elim
  · exact heq
  · rw [show B = v t ^ M from max_eq_left hlarge.le, ← v.map_pow] at hrest
    have hval := v.map_add_eq_of_lt_left hrest
    rw [← ht, v.map_pow] at hval
    exact hval.symm

/-- The single Newton side gives the two valuation identities for the actual
ordinary coordinate and its polynomial endpoint. These equations are in the
multiplicative value group before choosing a numerical normalization. -/
theorem ordinary_values {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
    (H : ℕ) (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H)
    (hM : H < 2 * ℓ + 1) {e t : R} (he : 0 < v e)
    (ha : ∀ i ∈ (low slots h β η α 0).support,
      v ((low slots h β η α 0).coeff i) ^ (2 * ℓ + 1) < v e ^ (2 * ℓ + 1 - i))
    (ht : (phi slots h β η α ℓ).eval t = e) :
    v t ^ (2 * ℓ + 1) = v e ∧
      v ((phi slots h β η α ℓ).divX.eval t) = v t ^ (2 * ℓ) := by
  let p := low slots h β η α 0
  have hd : p.natDegree < 2 * ℓ + 1 :=
    (natDegree_low_le slots h β η α 0 H h8 hslots).trans_lt hM
  have hphi : phi slots h β η α ℓ = X ^ (2 * ℓ + 1) + p := by
    simpa only [C_0, sub_zero] using cover_eq_X_pow_add_low slots h β η α ℓ 0
  have hroot := root_value_pow_eq_of_single_side v p.support p.coeff id he
    (fun _ hi => (le_natDegree_of_mem_supp _ hi).trans_lt hd) ha (by
      rw [← ht, hphi, eval_add, eval_pow, eval_X, eval_eq_sum]
      rfl)
  refine ⟨hroot, ?_⟩
  have hvt : v t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2 * ℓ + 1 ≠ 0)] at hroot
    exact he.ne hroot
  apply mul_left_cancel₀ hvt
  calc
    v t * v ((phi slots h β η α ℓ).divX.eval t) = v ((phi slots h β η α ℓ).eval t) := by
      simpa only [eval_mul, eval_X, v.map_mul] using
        congrArg (fun q : R[X] => v (q.eval t)) (X_mul_endpoint slots h β η α ℓ)
    _ = v t * v t ^ (2 * ℓ) := by rw [ht, ← hroot, pow_succ, mul_comm]

open IsDedekindDomain

/-- A Newton slope of denominator M forces the actual ramification index of
every extension of the discrete place to be divisible by M. Logarithms of
multiplicatively written discrete valuations are signed pole orders. -/
theorem dvd_ramificationIdx_of_coprime_pole_order
    {A K L B : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Field K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    {e : K} {t : L} {M : ℕ}
    (hcop : M.Coprime (WithZero.log (v.valuation K e)).natAbs)
    (hroot : w.valuation L t ^ M = w.valuation L (algebraMap K L e)) :
    M ∣ w.asIdeal.ramificationIdx A := by
  rw [← v.valuation_liesOver L w e,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at hroot
  have heq := congrArg (fun y => (WithZero.log y).natAbs) hroot
  simp only [WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at heq
  apply hcop.dvd_of_dvd_mul_right
  exact ⟨_, heq.symm⟩

/-- Consuming the full degree at one point gives total ramification, a trivial
residue extension and uniqueness of the point in the fibre. -/
theorem totally_ramified_of_index_dvd_and_rank_le
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B]
    (p : Ideal A) [p.IsPrime] [Fintype (p.primesOver B)] (w : p.primesOver B)
    {M : ℕ} (hdiv : M ∣ w.1.ramificationIdx A) (hdeg : Module.finrank A B ≤ M) :
    w.1.ramificationIdx A = M ∧ w.1.inertiaDeg A = 1 ∧
      Module.finrank A B = M ∧ ∀ w' : p.primesOver B, w' = w := by
  classical
  let weight (q : p.primesOver B) := q.1.ramificationIdx A * q.1.inertiaDeg A
  have hpos (q : p.primesOver B) : 0 < weight q :=
    Nat.mul_pos (q.1.ramificationIdx_pos A) (q.1.inertiaDeg_pos A)
  have hsum : ∑ q, weight q = Module.finrank A B :=
    Ideal.sum_ramification_inertia_eq_finrank p B
  have hw := Finset.add_sum_erase Finset.univ weight (Finset.mem_univ w)
  rw [hsum] at hw
  have hepos := w.1.ramificationIdx_pos A
  have hfpos := w.1.inertiaDeg_pos A
  have hM := Nat.le_of_dvd hepos hdiv
  have hef : w.1.ramificationIdx A ≤ weight w := Nat.le_mul_of_pos_right _ hfpos
  have he : w.1.ramificationIdx A = M := by omega
  have hwdeg : weight w = M := by omega
  have hweight : w.1.ramificationIdx A * w.1.inertiaDeg A = w.1.ramificationIdx A := hwdeg.trans he.symm
  have hf : w.1.inertiaDeg A = 1 := by nlinarith
  refine ⟨he, hf, by omega, fun w' => ?_⟩
  by_contra h
  have hi : w' ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  have hle := Finset.single_le_sum (f := weight) (fun q _ => Nat.zero_le (weight q)) hi
  have := hpos w'
  omega

/-- The Newton inequalities for the coefficients need only be checked downstairs.
Pulling them to the chosen prolongation and applying the single-side estimate
forces the denominator of the slope to divide its ramification index. -/
theorem dvd_ramificationIdx_of_single_side
    {A K L B ι : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B] [Field K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (s : Finset ι) (a : ι → K) (n : ι → ℕ) {e : K} {t : L} {M : ℕ}
    (he : 0 < v.valuation K e)
    (hcop : M.Coprime (WithZero.log (v.valuation K e)).natAbs)
    (hn : ∀ i ∈ s, n i < M)
    (ha : ∀ i ∈ s, v.valuation K (a i) ^ M < v.valuation K e ^ (M - n i))
    (ht : algebraMap K L e = t ^ M + ∑ i ∈ s, algebraMap K L (a i) * t ^ n i) :
    M ∣ w.asIdeal.ramificationIdx A := by
  have hbase (x : K) : w.valuation L (algebraMap K L x) =
      v.valuation K x ^ w.asIdeal.ramificationIdx A := by
    rw [← v.valuation_liesOver L w x,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  apply dvd_ramificationIdx_of_coprime_pole_order (t := t) v w hcop
  apply root_value_pow_eq_of_single_side (w.valuation L) s (fun i => algebraMap K L (a i)) n
      (by rw [hbase]; exact pow_pos he _) hn _ ht
  intro i hi
  rw [hbase, hbase, pow_right_comm (v.valuation K (a i)) _ M,
    pow_right_comm (v.valuation K e) _ (M - n i)]
  exact pow_lt_pow_left₀ (ha i hi) zero_le (w.asIdeal.ramificationIdx_pos A).ne'

/-- Choose an ordinary cover of degree coprime to the old discrete pole order,
with the auxiliary odd prime exceeding an arbitrary prescribed bound. -/
theorem exists_prime_coprime_ordinary_degree (P N : ℕ) (hP : 0 < P) :
    ∃ ℓ > N, ℓ.Prime ∧ Odd ℓ ∧ (2 * ℓ + 1).Coprime P := by
  obtain ⟨ℓ, hbound, hprime, hcong⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max N 2) (q := 2 * P) (a := -1)
      (by omega) ⟨-1, 0, by ring⟩
  refine ⟨ℓ, lt_of_le_of_lt (le_max_left _ _) hbound, hprime,
    hprime.odd_of_ne_two (by omega), ?_⟩
  have hmod : (ℓ : ℤ) ≡ -1 [ZMOD (P : ℤ)] :=
    hcong.of_dvd (by exact_mod_cast dvd_mul_left P 2)
  have hz : (ℓ : ZMod P) = -1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  apply (ZMod.isUnit_iff_coprime _ _).mp
  have heq : ((2 * ℓ + 1 : ℕ) : ZMod P) = -1 := by
    push_cast
    rw [hz]
    ring
  rw [heq]
  simp

end HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
