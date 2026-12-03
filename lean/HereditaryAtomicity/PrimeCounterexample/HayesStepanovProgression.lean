import HereditaryAtomicity.PrimeCounterexample.HayesStepanovBound

namespace HereditaryAtomicity.PrimeCounterexample

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The square-field Stepanov input. The degree divisor and the genus bound
are fixed for each curve and all of its rational deck translations. -/
def HayesSquarePointEstimate : Prop :=
  ∀ l r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ g : ℕ, ∀ N E : ℕ, ∀ hN : 0 < N,
    d ∣ N → Fintype.card k ^ N = p ^ E * p ^ E → g ^ 2 + 3*g + 1 < p ^ E →
    let _ : NeZero N := ⟨hN.ne'⟩
    let F := FiniteField.Extension k p N
    let _ : Fintype F := Fintype.ofFinite F
    ∀ a : Additive (HayesClassGroup k l r),
      hayesTranslatedLangPointCount k F N l r a ≤ p ^ E * p ^ E + (2*g + 1) * p ^ E

/-- One even progression makes all extension sizes squares and puts their
square roots above the genus threshold, starting at its first positive term. -/
theorem hayesLangTranslatedUpperEstimate_of_squarePointEstimate (h : HayesSquarePointEstimate k p) :
    HayesLangTranslatedUpperEstimate k p := by
  intro l r
  obtain ⟨d, hd, g, H⟩ := h l r
  obtain ⟨f, hp, hq⟩ := FiniteField.card k p
  let B := g ^ 2 + 3*g + 2
  let e := 2*d*B
  have hB : 0 < B := by dsimp only [B]; omega
  have he : 0 < e := Nat.mul_pos (Nat.mul_pos (by decide) hd) hB
  refine ⟨e, he, 2 * (g : ℝ) + 2, by positivity, ?_⟩
  intro j hj
  let _ : NeZero (e*j) := ⟨(Nat.mul_pos he hj).ne'⟩
  let F := FiniteField.Extension k p (e*j)
  let _ : Fintype F := Fintype.ofFinite F
  change ∀ a : Additive (HayesClassGroup k l r),
    (hayesTranslatedLangPointCount k F (e*j) l r a : ℝ) ≤
      (Fintype.card k : ℝ) ^ (e*j) - 1 + (2 * (g : ℝ) + 2) * Real.sqrt (Fintype.card k) ^ (e*j)
  intro a
  let m := d*B*j
  let E := (f : ℕ) * m
  have hstep : e*j = 2*m := by dsimp only [e, m]; ring
  have hdiv : d ∣ e*j := ⟨2*B*j, by dsimp only [e]; ring⟩
  have hm : B ≤ m := by
    calc
      B = 1 * B * 1 := by simp
      _ ≤ d * B * j := Nat.mul_le_mul (Nat.mul_le_mul_right B hd) hj
  have hE : m ≤ E := by
    calc
      m = 1 * m := (one_mul m).symm
      _ ≤ (f : ℕ) * m := Nat.mul_le_mul_right m f.property
  have hbound : g ^ 2 + 3*g + 1 < p ^ E :=
    (show g ^ 2 + 3*g + 1 < B by dsimp only [B]; omega).trans
      ((hm.trans hE).trans_lt (Nat.lt_pow_self hp.one_lt))
  have hroot : Fintype.card k ^ m = p ^ E := by rw [hq, ← pow_mul]
  have hsq : Fintype.card k ^ (e*j) = p ^ E * p ^ E := by
    rw [hstep, Nat.mul_comm 2 m, pow_mul, pow_two, hroot]
  have hpow : (Fintype.card k : ℝ) ^ (e*j) = ((p ^ E : ℕ) : ℝ) * ((p ^ E : ℕ) : ℝ) := by
    exact_mod_cast hsq
  have hsqrt : Real.sqrt (Fintype.card k) ^ (e*j) = ((p ^ E : ℕ) : ℝ) := by
    rw [hstep, pow_mul, Real.sq_sqrt (by positivity)]
    exact_mod_cast hroot
  have hcount : hayesTranslatedLangPointCount k F (e*j) l r a ≤
      p ^ E * p ^ E + (2*g + 1) * p ^ E := H (e*j) E (Nat.mul_pos he hj) hdiv hsq hbound a
  have hcountR : (hayesTranslatedLangPointCount k F (e*j) l r a : ℝ) ≤
      ((p ^ E : ℕ) : ℝ) * ((p ^ E : ℕ) : ℝ) + (2 * (g : ℝ) + 1) * ((p ^ E : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hone : (1 : ℝ) ≤ ((p ^ E : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (pow_pos hp.pos E))
  rw [hpow, hsqrt]
  nlinarith only [hcountR, hone]

theorem hsuCoefficientEstimate_of_squarePointEstimate (h : HayesSquarePointEstimate k p) :
    HsuCoefficientEstimate k := hsuCoefficientEstimate_of_langTranslatedUpper k p
      (hayesLangTranslatedUpperEstimate_of_squarePointEstimate k p h)

end HereditaryAtomicity.PrimeCounterexample
