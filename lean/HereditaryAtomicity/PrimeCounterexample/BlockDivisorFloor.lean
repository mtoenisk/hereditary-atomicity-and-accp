import HereditaryAtomicity.PrimeCounterexample.ChainBlocks

/-! # Removing late ratios from common divisors

A sufficiently small positive divisor is a nonempty block. If no late
ratio divides every member of a family, any common divisor represented by
a block contains an early ratio. The finitely many early ratios have a
uniformly positive size. Different family members can exclude different
late ratios.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open CharTwoCounterexample (ratioBlock)

variable {D k : Type*} [CommRing D] [IsDomain D] [Field k] [Algebra k D]

/-- A bound for the small divisors of a single member gives a positive
floor for all positive-size common divisors if every late ratio misses at
least one member. The family itself need not be finite. -/
theorem common_floor_of_smallBlocks_of_eventually_not_dvd
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    (v : Set D) {w : D} (hw : w ∈ v) (hw0 : w ≠ 0)
    (hblock : HasSmallBlockDivisors L k t w)
    (havoid : ∃ j, ∀ i ≥ j, ∃ x ∈ v, ¬ t i ∣ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : D, (∀ x ∈ v, d ∣ x) → 0 < L.degree d → δ ≤ L.degree d := by
  classical
  obtain ⟨N, ε, hε, hsmall⟩ := hblock
  obtain ⟨j, hj⟩ := havoid
  have initial (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ i < n, δ ≤ L.degree (t i) := by
    induction n with
    | zero => exact ⟨ε, hε, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hγε, hpre⟩ := ih
      refine ⟨min γ (L.degree (t n)), lt_min hγ (ht n), (min_le_left ..).trans hγε, ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (min_le_left ..).trans (hpre i h)
      · exact min_le_right ..
  obtain ⟨δ, hδ, hδε, hpre⟩ := initial j
  refine ⟨δ, hδ, fun d hd hpos => ?_⟩
  by_cases hcost : ε ≤ L.degree d
  · exact hδε.trans hcost
  obtain ⟨s, e, c, hc, hform, hs⟩ := hsmall d (hd w hw) hpos (lt_of_not_ge hcost)
  have hnonempty : s.Nonempty := by
    by_contra! he
    have hscalar : d = algebraMap k D c := by simpa [he, ratioBlock] using hform
    exact hpos.ne' ((congrArg L.degree hscalar).trans
      (L.map_unit _ ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k D))))
  obtain ⟨i, hi⟩ := hnonempty
  have hdiv : t i ∣ d := by
    rw [hform, ratioBlock]
    exact ((dvd_pow_self (t i) (hs i hi).1.ne').trans
      (Finset.dvd_prod_of_mem (fun l => t l ^ e l) hi)).mul_left _
  have hearly : i < j := by
    by_contra! h
    obtain ⟨x, hx, hmiss⟩ := hj i h
    exact hmiss (hdiv.trans (hd x hx))
  have hd0 := ne_zero_of_dvd_ne_zero hw0 (hd w hw)
  obtain ⟨b, hb⟩ := hdiv
  have hprod0 : t i * b ≠ 0 := hb ▸ hd0
  rw [hb, L.map_mul _ _ (left_ne_zero_of_mul hprod0) (right_ne_zero_of_mul hprod0)]
  exact (hpre i hearly).trans (le_add_of_nonneg_right (L.nonneg _ (right_ne_zero_of_mul hprod0)))

/-- Geometric survival excludes late ratios from the powers of a surviving
element. For each such power the small-block theorem yields its divisor floor. -/
theorem hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    {w : D} (hw : w ≠ 0) (hblock : HasSmallBlockDivisors L k t w)
    (havoid : ∃ j, ∀ i ≥ j, ¬ t i ∣ w) : HasDivisorFloor L w := by
  obtain ⟨j, hj⟩ := havoid
  obtain ⟨δ, hδ, hfloor⟩ := common_floor_of_smallBlocks_of_eventually_not_dvd L t ht
    {w} (Set.mem_singleton w) hw hblock (⟨j, fun i hi => ⟨w, Set.mem_singleton w, hj i hi⟩⟩)
  exact ⟨δ, hδ, fun d hd hpos _ => hfloor d (by simpa using hd) hpos⟩

end HereditaryAtomicity.PrimeCounterexample
