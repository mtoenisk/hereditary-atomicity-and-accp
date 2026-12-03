import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverSchedule
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinarySmooth
import HereditaryAtomicity.CharP.FrobeniusBasis
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Separating roots of the actual bounded-weight requests -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open OrdinaryPresentation

/-- The terminal multiplicity and roots of the earlier coordinates
give a single pure factor and a prime-to-characteristic terminal power
in the actual unscaled block. -/
theorem RawRequest.exists_terminal_root {A : Type*} [CommMonoid A]
    (p : ℕ) [Fact p.Prime] {i : ℕ} (a : RawRequest i) (y : ℕ → A)
    (hroot : ∀ j < i, ∃ x : A, x^(p*a.rootPower p)=y j) :
    ∃ l : ℕ, 0<l ∧ ¬p ∣ l ∧ ∃ t : A, (t^p*y i^l)^(a.rootPower p)=a.block y := by
  classical
  obtain ⟨l,hl⟩ := a.rootPower_dvd_terminal p
  have hpos : 0<l := Nat.pos_of_ne_zero (fun h => a.terminal_pos.ne' (by simpa [h] using hl))
  have hcop : ¬ p ∣ l := by
    rintro ⟨u,hu⟩
    apply pow_succ_padicValNat_not_dvd (p := p) a.terminal_pos.ne'
    exact ⟨u,by simpa only [RawRequest.rootPower,pow_succ,Nat.mul_assoc] using hl.trans (congrArg (a.rootPower p * ·) hu)⟩
  let z (j : ℕ) := if h : j < i then (hroot j h).choose else 1
  let t := ∏ j ∈ Finset.range i, (z j)^a.exponent j
  have ht : t^(p*a.rootPower p)=∏ j ∈ Finset.range i, (y j)^a.exponent j := by
    rw [show t=∏ j ∈ Finset.range i, (z j)^a.exponent j from rfl,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← pow_mul,Nat.mul_comm,pow_mul,show (z j)^(p*a.rootPower p)=y j from
      (by simpa [z,hj'] using (hroot j hj').choose_spec)]
  refine ⟨l,hpos,hcop,t,?_⟩
  rw [RawRequest.block,Finset.prod_range_succ,mul_pow,← pow_mul,ht,← pow_mul,Nat.mul_comm l,← hl]

/-- On a normalized affine input the extracted root is not a p-th power
even in the entire fraction field. A derivation at the chosen nonzero
sheet kills the pure factor and detects the terminal ratio. -/
theorem RawRequest.exists_separating_terminal_root {k A K : Type*} [Field k] [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Field K] [Algebra A K] [IsFractionRing A K] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP A p] [CharP K p]
    {i : ℕ} (a : RawRequest i) (y : ℕ → A) (β : A →ₐ[k] AlgebraicClosure k)
    (hroot : ∀ j < i, ∃ x : A, x^(p*a.rootPower p)=y j)
    (hv : β (a.block y) ≠ 0) (hy : ¬CriticalAt β (y i)) :
    ∃ g : A, g^(a.rootPower p)=a.block y ∧ algebraMap A K g ∉ CharP.pthPowers K p := by
  let := β.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) (y i)).mp hy
  obtain ⟨l,hl,hcop,t,ht⟩ := a.exists_terminal_root p y hroot
  have hg : β (t^p*y i^l) ≠ 0 := by
    intro hz
    apply hv
    rw [← ht,map_pow,hz,zero_pow (show a.rootPower p≠0 from (pow_pos (Fact.out : p.Prime).pos _).ne')]
  rw [map_mul,map_pow,map_pow] at hg
  have ht' := left_ne_zero_of_mul hg
  have hy' : β (y i) ≠ 0 := fun h => right_ne_zero_of_mul hg (by rw [h,zero_pow hl.ne'])
  have hl' : (l : AlgebraicClosure k) ≠ 0 := fun h => hcop ((CharP.cast_eq_zero_iff _ p l).mp h)
  have hdg : β (D (t^p*y i^l)) ≠ 0 := by
    simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,CharP.cast_eq_zero A p,
      zero_mul,mul_zero,add_zero,map_mul,map_pow,map_natCast]
    exact mul_ne_zero ht' (mul_ne_zero hl' (mul_ne_zero (pow_ne_zero _ hy') hD))
  refine ⟨t^p*y i^l,ht,?_⟩
  rintro ⟨u,hu⟩
  have hi : IsIntegral A u := (hu ▸ isIntegral_algebraMap).of_pow (Fact.out : p.Prime).pos
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A) hi
  have heq : b^p=t^p*y i^l := (IsFractionRing.injective A K) ((map_pow _ _ _).trans (hb ▸ hu))
  apply hdg
  rw [← heq,Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,map_zero]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
