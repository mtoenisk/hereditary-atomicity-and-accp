import Factorization.WeakACCP
import HereditaryAtomicity.AdditiveLengthCriteria

/-!
# Weak ACCP from a single endpoint

In the one-endpoint union a finite tuple lies in a common affine stage.
Remove the greatest power of the stage endpoint dividing the entire tuple
there. Reducedness of the endpoint divisor and the active-path argument
supply a positive floor for the ambient nonunit divisors of a residual.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {D : Type*} [CommRing D] [IsDomain D]

/-- A nonempty finite family of nonzero stage elements has a common endpoint
power leaving some residual indivisible by the endpoint in that stage. -/
theorem exists_common_endpoint_power (L : NonnegativeAdditiveLength D)
    (A : Subring D) (e : A) (he : (e : D) ≠ 0) (hpos : 0 < L.degree (e : D))
    (s : Finset D) (hs : s.Nonempty) (hn : ∀ x ∈ s, x ≠ 0)
    (hmem : ∀ x ∈ s, x ∈ A) :
    ∃ n : ℕ, (∀ x ∈ s, ∃ q : A, x = (e : D) ^ n * (q : D)) ∧
      ∃ x ∈ s, ∃ q : A, x = (e : D) ^ n * (q : D) ∧ ¬ e ∣ q := by
  classical
  let P (n : ℕ) := ∀ x ∈ s, ∃ q : A, x = (e : D) ^ n * (q : D)
  obtain ⟨a, ha⟩ := hs
  obtain ⟨N, hN⟩ := exists_nat_ge (L.degree a / L.degree e)
  have bound {n : ℕ} (h : P n) : n ≤ N := by
    obtain ⟨q, hq⟩ := h a ha
    have hq0 : (q : D) ≠ 0 := by
      intro hz
      exact hn _ ha (by simpa [hz] using hq)
    have hsize := congrArg L.degree hq
    rw [L.map_mul _ _ (pow_ne_zero _ he) hq0, L.map_pow _ he] at hsize
    have hle : (n : ℝ) ≤ L.degree a / L.degree e :=
      (le_div_iff₀ hpos).mpr (by linarith [L.nonneg _ hq0])
    exact_mod_cast hle.trans hN
  let n := Nat.findGreatest P N
  have hzero : P 0 := fun x hx => ⟨⟨x, hmem x hx⟩, by simp⟩
  have hcommon : P n := Nat.findGreatest_spec (Nat.zero_le N) hzero
  have hnext : ¬ P (n + 1) := fun h =>
    Nat.findGreatest_is_greatest (show n < n + 1 by omega) (bound h) h
  change ¬ ∀ x ∈ s, ∃ q : A, x = (e : D) ^ (n + 1) * (q : D) at hnext
  push Not at hnext
  obtain ⟨x, hx, hfail⟩ := hnext
  obtain ⟨q, hq⟩ := hcommon x hx
  refine ⟨n, hcommon, x, hx, q, hq, ?_⟩
  rintro ⟨b, rfl⟩
  exact hfail b (by simpa only [pow_succ, Subring.coe_mul, mul_assoc] using hq)

/-- Given atomicity, a common stage for each finite family, and a positive
ambient divisor floor for each element outside its stage endpoint ideal,
the ambient ring satisfies weak ACCP. -/
theorem isWeakACCP_of_endpoint_divisor_floor {ι : Type*}
    (hAtomic : Factorization.IsAtomicDomain D) (L : NonnegativeAdditiveLength D)
    (A : ι → Subring D) (e : (i : ι) → A i)
    (hcover : ∀ s : Finset D, s.Nonempty → ∃ i, ∀ x ∈ s, x ∈ A i)
    (he : ∀ i, (e i : D) ≠ 0) (hpos : ∀ i, 0 < L.degree (e i : D))
    (hfloor : ∀ i (q : A i), ¬ e i ∣ q → ∃ δ : ℝ, 0 < δ ∧
      ∀ b : D, b ≠ 0 → b ∣ (q : D) → ¬ IsUnit b → δ ≤ L.degree b) :
    Factorization.IsWeakACCP D := by
  refine ⟨hAtomic, ?_⟩
  intro s hs hn
  obtain ⟨i, hi⟩ := hcover s hs
  obtain ⟨n, hcommon, x, hx, q, hq, hnot⟩ :=
    exists_common_endpoint_power L (A i) (e i) (he i) (hpos i) s hs hn hi
  refine ⟨(e i : D) ^ n, ?_, x, hx, (q : D), hq, ?_⟩
  · intro y hy
    obtain ⟨b, hb⟩ := hcommon y hy
    exact ⟨(b : D), hb⟩
  · obtain ⟨δ, hδ, hgap⟩ := hfloor i q hnot
    have hq0 : (q : D) ≠ 0 := right_ne_zero_of_mul (hq ▸ hn x hx)
    exact (Factorization.hasBoundedFactorizations_of_realDegree L.degree L.map_unit
      L.map_mul hq0 δ hδ (fun b hb _ => L.nonneg b hb) hgap).acc_dvdNotUnit

end HereditaryAtomicity.PrimeCounterexample
