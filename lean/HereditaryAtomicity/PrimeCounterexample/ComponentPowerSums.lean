import HereditaryAtomicity.PrimeCounterexample.PowerSumGrowth

/-!
# Recovering reciprocal-root bounds from split-component point counts

Over an extension splitting the geometric components of a nonempty curve,
the main term is a positive integral multiple of a power of the field size.
The excess copies of that power can be combined with the reciprocal roots.
-/

namespace HereditaryAtomicity.PrimeCounterexample

/-- The same arithmetic progression suffices for all the power sums.
A point count with main coefficient `c ≥ 1` bounds every reciprocal root. -/
theorem norm_le_of_component_counts (s : Multiset ℂ) {q e c : ℕ}
    (hq : 0 < q) (he : 0 < e) (hc : 0 < c) (points : ℕ → ℕ) {C : ℝ}
    (htrace : ∀ j, 0 < j → (points j : ℂ) = (q : ℂ) ^ (e*j) - 1 -
      (s.map (fun z => z ^ (e*j))).sum)
    (hcount : ∀ j, 0 < j → |(c : ℝ) * (q : ℝ) ^ (e*j) - (points j : ℝ) - 1| ≤
      C * Real.sqrt q ^ (e*j)) {z : ℂ} (hz : z ∈ s) : ‖z‖ ≤ Real.sqrt q := by
  let u := s.map (fun z => z ^ e) + Multiset.replicate (c-1) ((q : ℂ) ^ e)
  have hq' : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hcast : ((c-1 : ℕ) : ℂ) = c - 1 := by
    rw [Nat.cast_sub (show 1 ≤ c from hc), Nat.cast_one]
  have hsum (j : ℕ) (hj : 0 < j) : (u.map (fun z => z ^ j)).sum =
      (((c : ℝ) * (q : ℝ) ^ (e*j) - (points j : ℝ) - 1 : ℝ) : ℂ) := by
    simp only [u, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, ← pow_mul, hcast,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_one]
    rw [htrace j hj]
    ring
  have hbound := norm_le_of_powerSum_growth u (pow_pos hq' e)
    (⟨C, fun n hn => by
      rw [hsum n hn, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
      exact hcount n hn⟩) (z := z ^ e) (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)))
  rw [norm_pow] at hbound
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hq'.le he.ne').mp hbound

end HereditaryAtomicity.PrimeCounterexample
