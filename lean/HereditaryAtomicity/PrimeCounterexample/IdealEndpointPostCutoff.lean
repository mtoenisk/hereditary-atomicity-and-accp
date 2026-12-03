import HereditaryAtomicity.PrimeCounterexample.CutoffBlocks

/-! # Divisor cutoffs in the chronological ordinary-then-balanced marked run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open CharTwoCounterexample.SmallDivisorDescent

variable {S K : Type*} [CommRing S] [Field K] [Algebra S K]

/-- In the post-ordinary repair the entire small divisor belongs to the
ordinary stage. Normality there reflects divisibility, so its ordinary
decomposition and exponent bound survive the following balanced repair. -/
theorem small_divisor_after_repair {A B C : Subalgebra S K} (hAB : A ≤ B) (hBC : B ≤ C)
    [IsIntegrallyClosed B] (integral : (Subalgebra.inclusion hBC).toRingHom.IsIntegral)
    (f : A) (y : B) (size : K → ℝ) (R : ℕ)
    (ordinary : ∀ g : B, g ∣ Subalgebra.inclusion hAB f → size g < 1 →
      ∃ (a : A) (n : ℕ), a ∣ f ∧ n ≤ R ∧ (g : K) = a*(y : K)^n)
    (repair : ∀ g : C, size g < 1 → (g : K) ∈ B)
    (g : C) (hg : g ∣ Subalgebra.inclusion (hAB.trans hBC) f) (small : size g < 1) :
    ∃ (a : A) (n : ℕ), a ∣ f ∧ n ≤ R ∧ (g : K) = a*(y : K)^n := by
  let b : B := ⟨g,repair g small⟩
  have hb : b ∣ Subalgebra.inclusion hAB f := dvd_of_integral_inclusion hBC integral hg
  exact ordinary b hb small

/-- Assemble the two actual affine inclusions of each chronological round
into the one increasing tower used by the marked pair and the general
bounded-block divisor theorem. -/
theorem post_repair_divisor_steps (A : ℕ →o Subalgebra S K)
    (B : ℕ → Subalgebra S K) (before : ∀ i, A i ≤ B i) (after : ∀ i, B i ≤ A (i+1))
    [∀ i, IsIntegrallyClosed (B i)] (integral : ∀ i, (Subalgebra.inclusion (after i)).toRingHom.IsIntegral)
    (f : A 0) (y : ∀ i, B i) (size : K → ℝ) (R : ℕ)
    (mono : ∀ i (g h : A i), h≠0 → g∣h → size g ≤ size h)
    (ordinary : ∀ i (g : B i), g ∣ Subalgebra.inclusion (before i) (cutoffInStage A f i) →
      size g < 1 → ∃ (a : A i) (n : ℕ), a ∣ cutoffInStage A f i ∧ n ≤ R ∧
        (g : K) = a*(y i : K)^n)
    (repair : ∀ i (g : A (i+1)), size g < 1 → (g : K) ∈ B i) :
    InterleavedDivisorSteps A f (fun _ => True) (fun i => Subalgebra.inclusion (after i) (y i)) size R where
  size_le_of_dvd := mono
  ordinary_descends i _ g hd hs := small_divisor_after_repair (before i) (after i) (integral i)
    (cutoffInStage A f i) (y i) size R (ordinary i) (repair i) g hd hs
  repair_mem _ h := (h trivial).elim
  repair_reflects _ h := (h trivial).elim

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
