import HereditaryAtomicity.ValuationPatch
import HereditaryAtomicity.JacobsonUnits

/-!
# Common poles on compact rank-one valuation families

Compactness upgrades pointwise Archimedean power domination to a uniform
exponent. Recursively combining finitely many pole witnesses therefore needs
no finite global-field model and no finite pole-support assumption.
-/

noncomputable section

namespace HereditaryAtomicity

open Set
open scoped ValuationPatch

universe u v
variable {K : Type u} [Field K]

/-- At a rank-one valuation, powers of a pole dominate any fixed element. -/
theorem exists_valuation_lt_pow_of_rankOne
    (W : ValuationSubring K) [W.valuation.RankOne] {c : K}
    (hc : 1 < W.valuation c) (d : K) :
    ∃ n : ℕ, W.valuation d < W.valuation (c ^ n) := by
  let : MulArchimedean (MonoidWithZeroHom.ValueGroup₀ (.ofClass W.valuation)) :=
    (Valuation.nonempty_rankOne_iff_mulArchimedean (v := W.valuation)).mp ⟨inferInstance⟩
  have hc' : 1 < W.valuation.restrict c :=
    lt_of_not_ge (fun h => not_le_of_gt hc (W.valuation.restrict_le_one_iff.mp h))
  obtain ⟨n, hn⟩ := MulArchimedean.arch (W.valuation.restrict d) hc'
  refine ⟨n + 1, W.valuation.restrict_lt_iff.mp ?_⟩
  rw [map_pow]
  exact hn.trans_lt (pow_lt_pow_right₀ hc' (Nat.lt_succ_self n))

/-- Strict comparison of two fixed nonzero-denominator values is patch clopen. -/
theorem isClopen_valuation_lt (a b : K) (hb : b ≠ 0) :
    IsClopen {W : ValuationSubring K | W.valuation a < W.valuation b} := by
  have hset : {W : ValuationSubring K | W.valuation a < W.valuation b} =
      {W : ValuationSubring K | a / b ∈ W.nonunits} := by
    ext W
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, W.mem_nonunits_iff, map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr (W.valuation.ne_zero_iff.mpr hb))).symm
  rw [hset]
  exact ValuationPatch.isClopen_nonunits (a / b)

/-- A common pole on a compact rank-one family admits a single exponent
whose value dominates a prescribed fixed element throughout the family. -/
theorem exists_uniform_pole_power {X : Set (ValuationSubring K)} (hX : IsCompact X)
    (hrank : ∀ W ∈ X, Nonempty W.valuation.RankOne) {c : K}
    (hc : ∀ W ∈ X, 1 < W.valuation c) (d : K) :
    ∃ n : ℕ, 0 < n ∧ ∀ W ∈ X, W.valuation d < W.valuation (c ^ n) := by
  classical
  by_cases hne : X.Nonempty
  · obtain ⟨W₀, hW₀⟩ := hne
    have hc0 : c ≠ 0 := by
      intro hz
      have h := hc W₀ hW₀
      simp [hz] at h
    let U : ℕ → Set (ValuationSubring K) :=
      fun n => {W | W.valuation d < W.valuation (c ^ n)}
    have hopen : ∀ n, IsOpen (U n) := fun n =>
      (isClopen_valuation_lt d (c ^ n) (pow_ne_zero n hc0)).isOpen
    have hcover : X ⊆ ⋃ n, U n := by
      intro W hW
      let := (hrank W hW).some
      obtain ⟨n, hn⟩ := exists_valuation_lt_pow_of_rankOne W (hc W hW) d
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    obtain ⟨s, hs⟩ := hX.elim_finite_subcover U hopen hcover
    refine ⟨s.sup id + 1, Nat.succ_pos _, ?_⟩
    intro W hW
    obtain ⟨n, hn, hval⟩ := Set.mem_iUnion₂.mp (hs hW)
    exact hval.trans_le (by
      simp only [map_pow]
      exact pow_le_pow_right₀ (hc W hW).le
        ((Finset.le_sup (f := id) hn).trans (Nat.le_succ _)))
  · exact ⟨1, Nat.one_pos, fun W hW => (hne ⟨W, hW⟩).elim⟩

/-- A finite collection of ring elements has a common pole on every point of
a compact rank-one family where at least one of those elements has a pole. -/
theorem exists_pole_cover_element_finset
    {X : Set (ValuationSubring K)} (hX : IsCompact X)
    (hrank : ∀ W ∈ X, Nonempty W.valuation.RankOne)
    (C : Subring K) {ι : Type v} (c : ι → C) (s : Finset ι) :
    ∃ d : C, ∀ W ∈ X, (∃ i ∈ s, 1 < W.valuation (c i : K)) →
      1 < W.valuation (d : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, hd⟩ := ih
    let Y : Set (ValuationSubring K) := X ∩ {W | (c i : K) ∉ W}
    have hY : IsCompact Y := hX.inter_right (ValuationPatch.isClopen_not_mem _).isClosed
    have hcY : ∀ W ∈ Y, 1 < W.valuation (c i : K) := by
      intro W hW
      exact lt_of_not_ge (fun h => hW.2 ((W.valuation_le_one_iff _).mp h))
    obtain ⟨n, hn, hdom⟩ := exists_uniform_pole_power hY
      (fun W hW => hrank W hW.1) hcY (d : K)
    refine ⟨d + c i ^ n, ?_⟩
    intro W hW hcover
    by_cases hci : 1 < W.valuation (c i : K)
    · have hWY : W ∈ Y := ⟨hW, fun hcW =>
        not_le_of_gt hci ((W.valuation_le_one_iff _).mpr hcW)⟩
      change 1 < W.valuation ((d : K) + (c i : K) ^ n)
      rw [W.valuation.map_add_eq_of_lt_right (hdom W hWY), map_pow]
      exact one_lt_pow₀ hci (Nat.ne_of_gt hn)
    · have hci' : W.valuation (c i : K) ≤ 1 := le_of_not_gt hci
      have hdW : 1 < W.valuation (d : K) := by
        apply hd W hW
        obtain ⟨j, hj, hval⟩ := hcover
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hci hval).elim
        · exact ⟨j, hj, hval⟩
      have hsmall : W.valuation ((c i : K) ^ n) < W.valuation (d : K) := by
        rw [map_pow]
        exact (pow_le_one₀ zero_le hci').trans_lt hdW
      change 1 < W.valuation ((d : K) + (c i : K) ^ n)
      rw [W.valuation.map_add_eq_of_lt_left hsmall]
      exact hdW

/-- If a compact rank-one family is outside a subring, one element of that
subring has a pole at every member of the family. -/
theorem exists_common_pole_on_compact
    {X : Set (ValuationSubring K)} (hX : IsCompact X)
    (hrank : ∀ W ∈ X, Nonempty W.valuation.RankOne)
    (C : Subring K) (hout : ∀ W ∈ X, ¬ C ≤ W.toSubring) :
    ∃ d : C, ∀ W ∈ X, 1 < W.valuation (d : K) := by
  classical
  have hcover : X ⊆ ⋃ c : C, {W : ValuationSubring K | (c : K) ∉ W} := by
    intro W hW
    obtain ⟨c, hc, hcW⟩ := SetLike.not_le_iff_exists.mp (hout W hW)
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcW⟩
  obtain ⟨s, hs⟩ := hX.elim_finite_subcover
    (fun c : C => {W : ValuationSubring K | (c : K) ∉ W})
    (fun c => (ValuationPatch.isClopen_not_mem (c : K)).isOpen) hcover
  obtain ⟨d, hd⟩ := exists_pole_cover_element_finset hX hrank C id s
  refine ⟨d, fun W hW => hd W hW ?_⟩
  obtain ⟨c, hc, hcW⟩ := Set.mem_iUnion₂.mp (hs hW)
  refine ⟨c, hc, lt_of_not_ge ?_⟩
  intro h
  exact hcW ((W.valuation_le_one_iff _).mp h)

end HereditaryAtomicity
