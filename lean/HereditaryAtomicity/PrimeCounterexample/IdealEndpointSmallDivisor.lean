import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryMinimum

/-! # Small elements in the global ordinary ideal-endpoint algebra

The pole test excludes every occupied negative slot, and the pole of the
last positive slot excludes exponent n. Thus a small divisor lies in the
old-coefficient polynomials in the ratio of degree strictly less than n.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open IdealEndpointGluing Polynomial
open scoped Polynomial WithZero

variable {A E : Type*} [CommRing A] [IsDomain A] [Field E] [Algebra A E]

omit [IsDomain A] in
/-- Once the occupied slots lie in the indicated interval, clearing the
common denominator gives an old-coefficient polynomial of degree below n. -/
theorem polynomial_of_occupied_slots (J : Ideal A) {y : E} (hy : y ≠ 0) {m n : ℕ}
    (hn : 0 < n) (c : Coefficients J m n)
    (hslots : ∀ i : Fin (m+n), (c i : A) ≠ 0 → m-1 ≤ i.val ∧ i.val-(m-1) < n) :
    ∃ P : A[X], P.natDegree < n ∧ aeval y P = expansion J y m n c := by
  classical
  let P : A[X] := ∑ i : Fin (m+n), monomial (i.val-(m-1)) (c i : A)
  refine ⟨P, ?_, ?_⟩
  · apply lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr ?_) (Nat.sub_lt hn zero_lt_one)
    intro k hk
    dsimp only [P]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hci : (c i : A) = 0
    · simp [hci]
    · have hi := (hslots i hci).2
      simp [coeff_monomial, show i.val-(m-1) ≠ k by omega]
  · change aeval y P = (∑ i, (c i : A) • y^i.val) / y^(m-1)
    rw [eq_div_iff (pow_ne_zero _ hy)]
    simp only [P, map_sum, aeval_monomial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hci : (c i : A) = 0
    · simp [hci]
    · rw [Algebra.smul_def, mul_assoc, ← pow_add, Nat.sub_add_cancel (hslots i hci).1]

/-- The actual pole test, applied to every coefficient of the signed global
basis. The late norm argument can use this polynomial over the old ring. -/
theorem small_has_ratio_polynomial (J : Ideal A) {y : E} {H W : A} {Q : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ) (hmeq : m = ℓ*q) (hQ : Q.natDegree < n)
    (hy : y ≠ 0) (hH : H ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (v : Valuation E ℤᵐ⁰) (hinj : Function.Injective (algebraMap A E))
    (hold : ∀ a : A, a ≠ 0 → (((v (algebraMap A E a)).log : ℤ) : ZMod (m+n)) = 0)
    (hprim : IsUnit (((v y).log : ℤ) : ZMod (m+n)))
    (L : NonnegativeAdditiveLength A) (scale θ μ : ℝ) (hscale : 0 ≤ scale)
    (hL : ∀ a : A, a ≠ 0 → L.degree a = scale * (v (algebraMap A E a)).log)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hμ : ∀ a ∈ J, a ≠ 0 → μ ≤ L.degree a)
    (hratio : scale * (v y).log = θ*(L.degree H/(ℓ : ℝ)))
    (hneg : 1 ≤ (1-θ)*μ) (htop : 1 ≤ (n : ℝ)*(scale*(v y).log))
    (z : extension J y) (hsmall : scale * (v (z : E)).log < 1) :
    ∃ P : A[X], P.natDegree < n ∧ aeval y P = (z : E) := by
  let e := coefficientEquiv J hm hmeq hQ hy hp hgen hli
  let c := e.symm z
  have he : expansion J y m n c = (z : E) :=
    congrArg (fun x : extension J y => (x : E)) (e.apply_symm_apply z)
  rw [← he]
  apply polynomial_of_occupied_slots J hy ((Nat.zero_le _).trans_lt hQ)
  intro i hi
  have ht := expansion_term_pole_le J v hinj hy hold hprim c 0 i hi
  simp only [Nat.add_zero, pow_zero, div_one, he] at ht
  have hcast : ((v (algebraMap A E (c i : A))).log : ℝ) + (i.val : ℝ)*(v y).log -
      ((m-1 : ℕ) : ℝ)*(v y).log ≤ (v (z : E)).log := by exact_mod_cast ht
  have hterm : L.degree (c i : A) + ((i.val : ℝ) - ((m-1 : ℕ) : ℝ))*(scale*(v y).log) < 1 := by
    rw [hL _ hi]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hcast hscale]
  have hlo : m-1 ≤ i.val := by
    by_contra! h
    have hgap := negative_slot_floor L J hℓ (Nat.sub_pos_of_lt h) hH hp (c i).property hi μ θ hμ hθ hθ'
    rw [Nat.cast_sub h.le, ← hratio] at hgap
    linarith
  refine ⟨hlo, ?_⟩
  by_contra! hn
  have hc0 := L.nonneg _ hi
  have hr : 0 ≤ scale*(v y).log := hratio ▸ mul_nonneg hθ (div_nonneg (L.nonneg H hH) (Nat.cast_nonneg _))
  have hni : (n : ℝ) ≤ (i.val : ℝ)-((m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show (n : ℤ) ≤ (i.val : ℤ)-(((m-1 : ℕ) : ℤ)) by omega)
  linarith [mul_le_mul_of_nonneg_right hni hr]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
