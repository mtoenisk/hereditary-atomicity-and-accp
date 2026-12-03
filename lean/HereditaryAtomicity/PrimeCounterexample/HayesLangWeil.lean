import HereditaryAtomicity.PrimeCounterexample.HayesLangCount
import HereditaryAtomicity.PrimeCounterexample.ComponentPowerSums

/-!
# A split-component point-count criterion for the Hayes Riemann hypothesis

It suffices to bound the ordinary point counts of a single explicit Lang
pullback for each pair of coefficient windows, over extensions of a fixed
splitting degree. The constant in the estimate and the number of components
may depend on those windows.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The Lang pullback points over a canonical finite extension of positive degree. -/
noncomputable def hayesLangExtensionCount (N l r : ℕ) (hN : 0 < N) : ℕ :=
  let _ : NeZero N := ⟨hN.ne'⟩
  let F := FiniteField.Extension k p N
  let _ : Fintype F := Fintype.ofFinite F
  hayesLangPointCount k F N l r

private theorem hayesLangExtensionCount_trace (N l r : ℕ) (hN : 0 < N) :
    (hayesLangExtensionCount k p N l r hN : ℂ) = (Fintype.card k : ℂ) ^ N - 1 -
      ((hayesReciprocalRoots k l r).map (fun z => z ^ N)).sum := by
  let : NeZero N := ⟨hN.ne'⟩
  let F := FiniteField.Extension k p N
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (Fintype.card k) ^ N := by
    simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p N
  change (hayesLangPointCount k F N l r : ℂ) = _
  rw [hayesLangPointCount_eq_identityClassMass k F hcard]
  exact hayesIdentityClassMass_eq_power_sum hN hcard l r

/-- A square-root point-count estimate after passing to a splitting field for
the geometric components. The normalization by the bounded term `1` allows
the trace identity to be applied directly. -/
def HayesLangComponentEstimate : Prop :=
  ∀ l r : ℕ, ∃ e : ℕ, ∃ he : 0 < e, ∃ c : ℕ, 0 < c ∧ ∃ C : ℝ, ∀ j : ℕ, ∀ hj : 0 < j,
    |(c : ℝ) * (Fintype.card k : ℝ) ^ (e*j) -
      hayesLangExtensionCount k p (e*j) l r (Nat.mul_pos he hj) - 1| ≤
      C * Real.sqrt (Fintype.card k) ^ (e*j)

/-- Ordinary point counts on the split components bound all reciprocal roots
of every nonprincipal Hayes character. -/
theorem hayesRH_of_langComponentEstimate (h : HayesLangComponentEstimate k p) :
    HayesReciprocalRootBound k := by
  intro l r χ hχ z hz
  obtain ⟨e, he, c, hc, C, hC⟩ := h l r
  let points (j : ℕ) := if hj : 0 < j then
    hayesLangExtensionCount k p (e*j) l r (Nat.mul_pos he hj) else 0
  apply norm_le_of_component_counts (hayesReciprocalRoots k l r) Fintype.card_pos he hc points
    (C := C) _ _ (mem_hayesReciprocalRoots.mpr ⟨χ, hχ, hz⟩)
  · intro j hj
    simpa only [points, dite_eq_left hj] using
      hayesLangExtensionCount_trace k p (e*j) l r (Nat.mul_pos he hj)
  · intro j hj
    simpa only [points, dite_eq_left hj] using hC j hj

/-- A Weil estimate on each geometric Lang pullback suffices for the
prescribed irreducibles used in the hereditary atomicity counterexample. -/
theorem hsuCoefficientEstimate_of_langComponentEstimate (h : HayesLangComponentEstimate k p) :
    HsuCoefficientEstimate k :=
  hsuCoefficientEstimate_of_hayesRH (hayesRH_of_langComponentEstimate k p h)

end HereditaryAtomicity.PrimeCounterexample
