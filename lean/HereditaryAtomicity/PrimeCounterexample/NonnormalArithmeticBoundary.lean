import HereditaryAtomicity.PrimeCounterexample.NonnormalAffineBoundary
import HereditaryAtomicity.PrimeCounterexample.NonnormalRootBoundary

/-! # The arithmetic prime determined by a normalized field valuation -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped WithZero

private theorem nontrivial_of_surjective {L : Type*} [Field L] (w : Valuation L ℤᵐ⁰)
    (hw : Function.Surjective w) : w.IsNontrivial := by
  obtain ⟨t,ht⟩ := hw (WithZero.exp (1:ℤ))
  exact ⟨t,by rw [ht]; exact WithZero.exp_ne_zero,
    by rw [ht]; exact (WithZero.one_lt_exp_iff.mpr (by decide)).ne'⟩

/-- A nontrivial discrete valuation bounded on a Dedekind domain is the
normalized adic valuation of its centre whenever that centre is nonzero. -/
theorem exists_adic_prime_of_bounded {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] (w : Valuation L ℤᵐ⁰)
    (hw : Function.Surjective w) (bounded : ∀ b : R, w (algebraMap R L b) ≤ 1)
    (center : ∃ b : R, b ≠ 0 ∧ w (algebraMap R L b) < 1) :
    ∃ Q : HeightOneSpectrum R, Q.valuation L = w := by
  let j := (algebraMap R L).codRestrict w.valuationSubring.toSubring bounded
  let q := (IsLocalRing.maximalIdeal w.valuationSubring).comap j
  have mem (b : R) : b ∈ q ↔ w (algebraMap R L b) < 1 := w.mem_maximalIdeal_iff
  obtain ⟨b,hb,hs⟩ := center
  have hq : q ≠ ⊥ := fun e => hb (by simpa [e] using (mem b).2 hs)
  let Q : HeightOneSpectrum R := ⟨q,Ideal.comap_isPrime ..,hq⟩
  have : w.IsNontrivial := nontrivial_of_surjective w hw
  have sub : Q.valuationSubringAtPrime L ≤ w.valuationSubring := by
    rintro x ⟨a,s,hs,rfl⟩
    have hval : w (algebraMap R L s)=1 := le_antisymm (bounded s)
      (not_lt.mp (fun h => hs ((mem s).mpr h)))
    change w (algebraMap R L a * (algebraMap R L s)⁻¹) ≤ 1
    simpa only [map_mul,map_inv₀,hval,inv_one,mul_one] using bounded a
  have nontop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨t,ht⟩ := hw (WithZero.exp (1:ℤ))
    intro h
    have memt : t ∈ w.valuationSubring := by simp [h]
    have le : w t ≤ 1 := memt
    rw [ht] at le
    exact (WithZero.one_lt_exp_iff.mpr (by decide)).not_ge le
  have equal := ValuationSubring.eq_of_le_of_ne_top (Q.valuationSubringAtPrime L) sub nontop
  rw [Q.valuationSubringAtPrime_eq_valuationSubring] at equal
  let u := Q.valuation L
  have e := (Valuation.isEquiv_iff_valuationSubring u w).mpr equal
  let a := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt u
  let c := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt w
  have h : a=e.orderMonoidIso.trans c := FunctionField.orderMonoidIso_withZeroMulInt_unique _ _
  refine ⟨Q,?_⟩
  ext y
  calc
    u y = a (u.restrict y) := (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective (Q.valuation_surjective L) y).symm
    _ = c (w.restrict y) := by rw [h]; exact congrArg c (e.orderMonoidIso_spec y)
    _ = w y := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hw y

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
