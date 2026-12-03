import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBasis
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Valuation.Basic

/-! # Valuations of the signed ideal-power basis

After clearing the common denominator, the exponents in the expansion are
consecutive and lie below the extension degree. Distinct occupied terms have
distinct valuation classes modulo that degree. Dividing by another power of
the ratio gives the corresponding rule for the next endpoint ideal.
-/

open scoped WithZero

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

private theorem numerator_maximum (v : Valuation E ℤᵐ⁰)
    (hinj : Function.Injective (algebraMap A E)) {M : ℕ} {y : E} (hy : y ≠ 0)
    (hold : ∀ a : A, a ≠ 0 → ((v (algebraMap A E a)).log : ZMod M) = 0)
    (hprim : IsUnit ((v y).log : ZMod M)) (c : Fin M → A) (hc : ∃ i, c i ≠ 0) :
    ∃ k, c k ≠ 0 ∧ v (∑ i, c i • y^i.val) = v (c k • y^k.val) ∧
      ∀ i, i ≠ k → v (c i • y^i.val) < v (c k • y^k.val) := by
  classical
  let T (i : Fin M) := c i • y^i.val
  have ht (i : Fin M) (hi : c i ≠ 0) : v (T i) ≠ 0 := by
    simp only [T, Algebra.smul_def]
    exact v.ne_zero_iff.mpr (mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hi) (pow_ne_zero _ hy))
  have cl (i : Fin M) (hi : c i ≠ 0) :
      ((v (T i)).log : ZMod M) = (i.val : ZMod M) * ((v y).log : ZMod M) := by
    simp only [T, Algebra.smul_def, map_mul, map_pow,
      WithZero.log_mul (v.ne_zero_iff.mpr ((map_ne_zero_iff _ hinj).mpr hi))
        (pow_ne_zero _ (v.ne_zero_iff.mpr hy)), WithZero.log_pow,
      Int.cast_add, Int.cast_mul, hold _ hi, zero_add]
    change ((i.val : ℤ) : ZMod M) * _ = _
    rw [Int.cast_natCast]
  obtain ⟨j,hj⟩ := hc
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun i => v (T i)) ⟨j,Finset.mem_univ _⟩
  have hpos := (pos_iff_ne_zero.mpr (ht j hj)).trans_le (hk j (Finset.mem_univ _))
  have hck : c k ≠ 0 := fun h => hpos.ne' (by simp [T,h])
  have hlt (i : Fin M) (hi : i ≠ k) : v (T i) < v (T k) := by
    by_cases hci : c i = 0
    · simpa [T,hci] using hpos
    apply lt_of_le_of_ne (hk i (Finset.mem_univ _))
    intro h
    have he := congrArg (fun z : ℤᵐ⁰ => (z.log : ZMod M)) h
    change ((v (T i)).log : ZMod M) = ((v (T k)).log : ZMod M) at he
    rw [cl i hci, cl k hck] at he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hprim.mul_right_cancel he)
    exact hi (Fin.ext (hm.eq_of_lt_of_lt i.isLt k.isLt))
  refine ⟨k,hck,v.map_sum_eq_of_lt (Finset.mem_univ k) ?_,hlt⟩
  intro i hi
  exact hlt i (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h))

/-- A unique occupied shifted monomial attains the valuation of the actual
fractional expansion, also after division by any further ratio power. -/
theorem expansion_maximum (J : Ideal A) (v : Valuation E ℤᵐ⁰)
    (hinj : Function.Injective (algebraMap A E)) {m n : ℕ} {y : E} (hy : y ≠ 0)
    (hold : ∀ a : A, a ≠ 0 → ((v (algebraMap A E a)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v y).log : ZMod (m+n))) (c : Coefficients J m n)
    (hc : ∃ i, (c i : A) ≠ 0) (r : ℕ) :
    ∃ k, (c k : A) ≠ 0 ∧ v (expansion J y m n c / y^r) =
      v (((c k : A) • y^k.val) / y^(m-1+r)) ∧ ∀ i, i ≠ k →
        v (((c i : A) • y^i.val) / y^(m-1+r)) < v (((c k : A) • y^k.val) / y^(m-1+r)) := by
  obtain ⟨k,hk,hmax,hlt⟩ := numerator_maximum v hinj hy hold hprim (fun i => (c i : A)) hc
  refine ⟨k,hk,?_,fun i hi => ?_⟩
  · change v (((∑ i, (c i : A) • y^i.val)/y^(m-1))/y^r) = _
    rw [div_div, ← pow_add, map_div₀, map_div₀, hmax]
  · rw [map_div₀, map_div₀]
    apply (div_lt_div_iff_of_pos_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ hy)))).mpr
    exact hlt i hi

/-- Every occupied slot contributes at most the pole order of the
expansion. The shift is m−1 for the ordinary algebra and m for its
numerator divided by the ratio, as in the next endpoint ideal. -/
theorem expansion_term_pole_le (J : Ideal A) (v : Valuation E ℤᵐ⁰)
    (hinj : Function.Injective (algebraMap A E)) {m n : ℕ} {y : E} (hy : y ≠ 0)
    (hold : ∀ a : A, a ≠ 0 → ((v (algebraMap A E a)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v y).log : ZMod (m+n))) (c : Coefficients J m n)
    (r : ℕ) (i : Fin (m+n)) (hi : (c i : A) ≠ 0) :
    (v (algebraMap A E (c i : A))).log + (i.val : ℤ)*(v y).log -
      ((m-1+r : ℕ) : ℤ)*(v y).log ≤ (v (expansion J y m n c / y^r)).log := by
  obtain ⟨k,hk,hmax,hlt⟩ := expansion_maximum J v hinj hy hold hprim c ⟨i,hi⟩ r
  let term (j : Fin (m+n)) := ((c j : A) • y^j.val) / y^(m-1+r)
  have hy' := v.ne_zero_iff.mpr hy
  have ht (j : Fin (m+n)) (hj : (c j : A) ≠ 0) : v (term j) ≠ 0 := by
    simp only [term, Algebra.smul_def]
    apply v.ne_zero_iff.mpr
    exact div_ne_zero (mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hj) (pow_ne_zero _ hy))
      (pow_ne_zero _ hy)
  have hv : v (term i) ≤ v (term k) := by
    by_cases he : i = k
    · exact he ▸ le_rfl
    · exact (hlt i he).le
  have hlog := (WithZero.log_le_log (ht i hi) (ht k hk)).mpr hv
  rw [hmax]
  convert hlog using 1
  simp only [term, Algebra.smul_def]
  rw [map_div₀, v.map_mul, map_pow, map_pow,
    WithZero.log_div (mul_ne_zero (v.ne_zero_iff.mpr ((map_ne_zero_iff _ hinj).mpr hi))
      (pow_ne_zero _ hy')) (pow_ne_zero _ hy'),
    WithZero.log_mul (v.ne_zero_iff.mpr ((map_ne_zero_iff _ hinj).mpr hi)) (pow_ne_zero _ hy')]
  simp only [WithZero.log_pow, Int.nsmul_eq_mul]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
