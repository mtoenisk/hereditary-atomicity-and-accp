import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryChoice

/-! # Reserving a genuine pure slot in the protected ordinary equation

A single Frobenius interpolation matches the pure generator at all marked
closed points before an exponent is chosen. Adding the difference to the
linear ratio coefficient preserves all the originally protected fibres,
while supplying the desired horizontal derivative. Its pole enters the
round's lower bound before the prime choice.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryInfinity
open scoped Polynomial WithZero

private theorem coefficientSide_add_zero {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {e : K} {F G : K[X]} {m n : ℕ} (h : 0<m+n)
    (hF : CoefficientSide v e 0 F m n) (hG : CoefficientSide v e 0 G m n) :
    CoefficientSide v e 0 (F+G) m n := by
  have hall (P : K[X]) (hP : CoefficientSide v e 0 P m n) (j : ℕ) :
      (v (P.coeff j))^(m+n) ≤ (v (e^m))^(n-j) := by
    by_cases hj : P.coeff j=0
    · simp [hj,zero_pow h.ne']
    simpa using hP j (by simpa using mem_support_iff.mpr hj)
  intro j _
  simp only [map_zero,sub_zero,coeff_add]
  have hle := pow_le_pow_left₀ zero_le (v.map_add (F.coeff j) (G.coeff j)) (m+n)
  exact hle.trans (by rcases le_total (v (F.coeff j)) (v (G.coeff j)) with hj|hj
                      · simpa [max_eq_right hj] using hall G hG j
                      · simpa [max_eq_left hj] using hall F hF j)

/-- The linear slot can be perturbed while retaining all residue polynomials
of the fixed-field construction, the same small slope, and the Newton side.
The input order may be singular. -/
theorem exists_protected_pure_slot {p : ℕ} [Fact p.Prime] {A K ι : Type*}
    [CommRing A] [Field K] [Algebra A K] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    [CharP A p] [Fintype ι] (e U : A) (v : Valuation K ℤᵐ⁰) (he : 0<(v (algebraMap A K e)).log)
    (I : ι ↪ Ideal A) (hI : ∀ i, (I i).IsMaximal)
    (hsu : ∀ i, ClosedPointHsuEstimate p (I i) (hI i))
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (hFrob : ∀ x ∈ twists, x^p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists) (round : ℕ) :
    ∃ r ≥ round, ∃ Q : CurveEquation p e v I twists r, ∃ G : A[X],
      (∀ j, ∃ a : A, G.coeff j=a^p) ∧
      (G+C U*X).natDegree<Q.n ∧ (G+C U*X).coeff 0=1 ∧
      (∀ i, (G+C U*X).map (Ideal.Quotient.mk (I i))=Q.lower.map (Ideal.Quotient.mk (I i))) ∧
      CoefficientSide v (algebraMap A K e) 0 ((G+C U*X).map (algebraMap A K)) Q.m Q.n := by
  classical
  let pole (a : A) := (v (algebraMap A K a)).log
  obtain ⟨V,_,_,_,heval⟩ := exists_bounded_frobenius_interpolation_space (k := ZMod p) (p := p)
    pole I hI I.injective
  obtain ⟨b,hb⟩ := heval.surjective (fun i => Ideal.Quotient.mk (I i) U)
  let δ := U-(b : A)^p
  let r := round+4*(pole δ).toNat+2
  obtain ⟨Q⟩ := exists_curveEquation e v he I hI hsu twists hFrob hinv r
  have hlarge : 4*(pole δ).toNat+2 ≤ Q.m := (by dsimp [r]; omega : 4*(pole δ).toNat+2 ≤ r) |>.trans Q.late
  have hbase : 2*Q.m<Q.m+Q.n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
    change 2^1 ≤ 2^(r+3)
    exact Nat.pow_le_pow_right (by decide) (by omega))) Q.loss
  have hratio : Q.m+Q.n ≤ 2*(Q.n-1) := by
    have hh : 4*Q.m < Q.m+Q.n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
      change 2^2 ≤ 2^(r+3)
      exact Nat.pow_le_pow_right (by decide) (by omega))) Q.loss
    omega
  let G := Q.lower-C ((b : A)^p)*X
  have hform : G+C U*X=Q.lower+C δ*X := by simp only [G,δ,map_sub]; ring
  refine ⟨r,by dsimp [r]; omega,Q,G,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨a,ha⟩ := Q.powers j
    by_cases hj : j=1
    · subst j
      exact ⟨a-(b : A),by simp only [G,coeff_sub,coeff_C_mul,coeff_X_one,mul_one,ha,sub_pow_char]⟩
    · exact ⟨a,by simp only [G,coeff_sub,coeff_C_mul,coeff_X,ite_eq_right (Ne.symm hj),mul_zero,sub_zero,ha]⟩
  · rw [hform]
    apply (natDegree_add_le ..).trans_lt
    have hdeg : (C δ*X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le δ 1
    exact max_lt Q.degree_lt (hdeg.trans_lt (by omega))
  · rw [hform,coeff_add]
    simp [Q.constant]
  · intro i
    have hδ : Ideal.Quotient.mk (I i) δ=0 := by
      rw [show δ=U-(b : A)^p from rfl,map_sub,sub_eq_zero]
      exact (congrFun hb i).symm
    simp [hform,hδ]
  · rw [hform,Polynomial.map_add]
    apply coefficientSide_add_zero v (by omega) Q.side
    have hne : algebraMap A K e ≠ 0 := fun h => by simp [h] at he
    apply coefficientSide_of_pole_bounds v (by omega) hne
    intro j hj
    have h₁ : j=1 := by
      by_contra hj'
      exact (mem_support_iff.mp hj) (by simp [coeff_C_mul,coeff_X,Ne.symm hj'])
    subst j
    simp only [map_zero,sub_zero,coeff_map,coeff_C_mul,coeff_X_one,mul_one]
    have hpole : 2*(pole δ) ≤ (Q.m : ℤ) := by omega
    have hm : (0 : ℚ) ≤ Q.m := by positivity
    have hnr : (0 : ℚ) ≤ (Q.n-1 : ℕ) := by positivity
    have hr₁ : (Q.m+Q.n : ℚ) ≤ 2*((Q.n-1 : ℕ) : ℚ) := by exact_mod_cast hratio
    have hP : (1 : ℚ) ≤ (v (algebraMap A K e)).log := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    have hden : (0 : ℚ)<Q.m+Q.n := by exact_mod_cast Nat.add_pos_left Q.m_pos Q.n
    apply (le_div_iff₀ hden).mpr
    change ((pole δ : ℤ) : ℚ)*_ ≤ _
    have h₁ := mul_le_mul_of_nonneg_right (show (2 : ℚ)*(pole δ) ≤ Q.m by exact_mod_cast hpole)
      (add_nonneg hm (by positivity : (0 : ℚ) ≤ Q.n))
    have h₂ := mul_le_mul_of_nonneg_left hr₁ hm
    have h₃ := mul_le_mul_of_nonneg_left hP (mul_nonneg hnr hm)
    linarith only [h₁,h₂,h₃]

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
