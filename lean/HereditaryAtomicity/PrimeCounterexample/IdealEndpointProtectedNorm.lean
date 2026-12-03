import HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess

/-! # The sharp protected norm bound for a marked ideal pair

The irreducible nonzero-sheet residues have degree at least n. A polynomial
of degree strictly less than n has zero excess there. The zero-sheet budget m
therefore gives contraction as soon as mR < M, including the very first round.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open Polynomial IsDedekindDomain OrdinaryNormExcess OrdinaryResidueFactors CharTwoCounterexample
open CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial WithZero

noncomputable section

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

local instance (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField := residueExtension P Q

/-- The exact inequality at one protected prime for the sum of the sheet
orders, from the degrees of the nonzero ratio residues and the total degree
of the zero sheets. -/
theorem protected_fibre_excess [Module.Free A B]
    (P : HeightOneSpectrum A) (y : B) {m n : ℕ}
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    (hNZ : ∀ Q : P.asIdeal.primesOver B, algebraMap B Q.val.ResidueField y ≠ 0 →
      n ≤ (residuePolynomial P Q y).natDegree)
    (hZ : ∀ s : Finset (P.asIdeal.primesOver B),
      (∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) → ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m)
    {f : A} (hf : f ≠ 0) (q : A[X]) (hq : q.natDegree < n) (hc : q.coeff 0 ≠ 0)
    (hdiv : aeval y q ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, q.coeff j ≠ 0 → ord P b ≤ ord P (q.coeff j)) ∧
      0 ≤ fibreOrder P (aeval y q) - Module.finrank A B * ord P b ∧
      fibreOrder P (aeval y q) - Module.finrank A B * ord P b ≤
        m*(R : ℤ)*(ord P (q.coeff 0) - ord P b) := by
  classical
  have empty_test (s : Finset (P.asIdeal.primesOver B))
      (hs : ∀ Q ∈ s, algebraMap B Q.val.ResidueField y ≠ 0)
      (u : P.asIdeal.ResidueField[X]) (hu : u ≠ 0) (hd : u.natDegree ≤ q.natDegree)
      (hroot : ∀ Q ∈ s, aeval (algebraMap B Q.val.ResidueField y) u = 0) :
      ∑ Q ∈ s, Q.val.inertiaDeg A ≤ 0 := by
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ =>
      ((hd.trans_lt hq).not_ge ((hNZ Q (hs Q hQ)).trans
        (natDegree_le_of_dvd (residuePolynomial_dvd P Q y (hroot Q hQ)) hu)))
    simp [hempty]
  obtain ⟨b,hb,hmin,hpos,hmax⟩ := fibre_excess_bounds_of_residue_tests P y hrad hf q hc hdiv hR
    empty_test hZ
  exact ⟨b,hb,hmin,hpos,by simpa using hmax⟩

/-- The exact inequality at one protected prime for the order of the actual
norm, from the degrees of the nonzero ratio residues and the total degree
of the zero sheets. -/
theorem protected_intNorm_excess [Module.Free A B]
    [@Algebra.IsSeparable (FractionRing A) (FractionRing B) _ _ (FractionRing.liftAlgebra A (FractionRing B))]
    (P : HeightOneSpectrum A) (y : B) {m n : ℕ}
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    (hNZ : ∀ Q : P.asIdeal.primesOver B, algebraMap B Q.val.ResidueField y ≠ 0 →
      n ≤ (residuePolynomial P Q y).natDegree)
    (hZ : ∀ s : Finset (P.asIdeal.primesOver B),
      (∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) → ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m)
    {f : A} (hf : f ≠ 0) (q : A[X]) (hq : q.natDegree < n) (hc : q.coeff 0 ≠ 0)
    (hdiv : aeval y q ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, q.coeff j ≠ 0 → ord P b ≤ ord P (q.coeff j)) ∧
      0 ≤ ord P (Algebra.intNorm A B (aeval y q)) - Module.finrank A B * ord P b ∧
      ord P (Algebra.intNorm A B (aeval y q)) - Module.finrank A B * ord P b ≤
        m*(R : ℤ)*(ord P (q.coeff 0) - ord P b) := by
  classical
  have hnz : aeval y q ≠ 0 := ne_zero_of_dvd_ne_zero
    ((map_ne_zero_iff (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)).mpr hf) hdiv
  rw [ord_intNorm_eq_fibreOrder P _ hnz]
  exact protected_fibre_excess P y hrad hNZ hZ hf q hq hc hdiv hR

/-- If every nonzero residue has sufficient degree, the marked-divisor norm
argument only needs mR<M. A positive degree of q would force strictly positive
pole excess over the weighted content. -/
theorem constant_of_protected_norm {C ι : Type*} [CommRing C] (q : C[X])
    (places : Finset ι) (weight content normOrder constantOrder leadOrder : ι → ℝ)
    (M m R : ℕ) (hsmall : m*R < M) (ρ h : ℝ) (hρ : 0 < ρ)
    (hw : ∀ P ∈ places, 0 ≤ weight P)
    (hlocal : ∀ P ∈ places, normOrder P - M*content P ≤
      (m : ℝ)*R*(constantOrder P-content P))
    (hnorm : divisorSizeOn places weight normOrder = M*h)
    (hconstant : divisorSizeOn places weight constantOrder ≤ h)
    (hcontent : ∀ P ∈ places, content P ≤ leadOrder P)
    (hlead : divisorSizeOn places weight leadOrder + q.natDegree*ρ ≤ h) :
    q = Polynomial.C (q.coeff 0) := by
  have hcont : divisorSizeOn places weight content ≤ divisorSizeOn places weight leadOrder :=
    Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hcontent P hP) (hw P hP)
  have hsum := weighted_ordinary_norm_bound places weight normOrder content (fun _ => 0)
    constantOrder M 0 m R hw (fun P hP => by simpa using hlocal P hP)
  simp only [Nat.cast_zero, zero_mul, zero_add] at hsum
  rw [hnorm, ← mul_sub] at hsum
  have hmR : (m : ℝ)*R < M := by exact_mod_cast hsmall
  have hnow := hsum.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hconstant _) (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg R)))
  apply eq_C_of_natDegree_eq_zero
  by_contra! hd
  have hj : 0 < (q.natDegree : ℝ)*ρ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hρ
  have hpos : 0 < h-divisorSizeOn places weight content := by linarith
  exact (mul_lt_mul_of_pos_right hmR hpos).not_ge hnow

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
