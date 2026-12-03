import HereditaryAtomicity.PrimeCounterexample.HayesTranslatedPoints
import HereditaryAtomicity.PrimeCounterexample.HayesLangWeil

namespace HereditaryAtomicity.PrimeCounterexample

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A one-sided Stepanov estimate for all translated Frobenius counts on one
Hayes Lang curve. The positive step `e` and the error constant can depend on
the two coefficient windows. In particular, `e` may be even, so the sizes of
all extension fields in the progression can be squares. -/
def HayesLangTranslatedUpperEstimate : Prop :=
  ∀ l r : ℕ, ∃ e : ℕ, ∃ he : 0 < e, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ hj : 0 < j,
    let _ : NeZero (e*j) := ⟨(Nat.mul_pos he hj).ne'⟩
    let F := FiniteField.Extension k p (e*j)
    let _ : Fintype F := Fintype.ofFinite F
    ∀ a : Additive (HayesClassGroup k l r),
      (hayesTranslatedLangPointCount k F (e*j) l r a : ℝ) ≤
        (Fintype.card k : ℝ) ^ (e*j) - 1 + C * Real.sqrt (Fintype.card k) ^ (e*j)

/-- Summing the class deficits gives the two-sided estimate at the identity
with leading coefficient one and error constant `|G(k)| * C`. -/
theorem hayesLangComponentEstimate_of_translatedUpper (h : HayesLangTranslatedUpperEstimate k p) :
    HayesLangComponentEstimate k p := by
  intro l r
  obtain ⟨e, he, C, hC, hu⟩ := h l r
  refine ⟨e, he, 1, by decide, (Nat.card (HayesClassGroup k l r) : ℝ) * C, ?_⟩
  intro j hj
  let _ : NeZero (e*j) := ⟨(Nat.mul_pos he hj).ne'⟩
  let F := FiniteField.Extension k p (e*j)
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = Fintype.card k ^ (e*j) := by
    simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p (e*j)
  have hupper (a : Additive (HayesClassGroup k l r)) :
      (hayesClassMass k F (e*j) l r a : ℝ) ≤ (Fintype.card k : ℝ) ^ (e*j) - 1 +
        C * Real.sqrt (Fintype.card k) ^ (e*j) := by
    rw [← hayesTranslatedLangPointCount_eq_classMass k F hcard l r a]
    exact hu j hj a
  have hD : 0 ≤ C * Real.sqrt (Fintype.card k) ^ (e*j) :=
    mul_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  have herr := hayesIdentityClassMass_abs_sub_le_of_upper hcard l r hD hupper
  change |((1 : ℕ) : ℝ) * (Fintype.card k : ℝ) ^ (e*j) -
    (hayesLangPointCount k F (e*j) l r : ℝ) - 1| ≤ _
  rw [Nat.cast_one, one_mul, hayesLangPointCount_eq_identityClassMass k F hcard l r, mul_assoc]
  exact herr

/-- A uniform upper estimate for the translated counts on one progression
implies Hsu's prescribed-coefficient estimate. -/
theorem hsuCoefficientEstimate_of_langTranslatedUpper (h : HayesLangTranslatedUpperEstimate k p) :
    HsuCoefficientEstimate k :=
  hsuCoefficientEstimate_of_langComponentEstimate k p (hayesLangComponentEstimate_of_translatedUpper k p h)

end HereditaryAtomicity.PrimeCounterexample
