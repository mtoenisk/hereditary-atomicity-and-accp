import HereditaryAtomicity.PrimeCounterexample.MixedProjection

/-!
# Finite projection and geometric separation with two endpoint colours

There are s transverse coordinates and s+2 disjoint blocks. A nonpolar
ratio at a transverse form of maximal value starts a cone only for its own
colour. An affine zero of a ratio lies on its seed divisor.
-/

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

open MixedProjection

variable {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Once a maximal transverse form starts the cone of a colour, that
colour remains in its cone at every later step. The other colour retains
the endpoint exactly, and global chronological slope bounds still apply. -/
theorem later_ratio_of_same_colour {length : ℕ} {U : Γ} (colour : ℕ → Bool)
    (E : Bool → ℕ → Γ) (ratio : ℕ → Γ) (N m : ℕ → ℕ) (regular : ℕ → Prop)
    (hU : 1 < U) (hN : ∀ i < length, 0 < N i) (hm : ∀ i < length, 0 < m i)
    (hslope : ∀ i, i + 1 < length → m i * N (i+1) * 4 ≤ N i * m (i+1))
    (hkeep : ∀ i < length, ∀ c, c ≠ colour i → E c (i+1) = E c i)
    (hcone : ∀ i < length, 1 < E (colour i) i → U ^ (4*N i) ≤ E (colour i) i ^ m i →
      1 < ratio i ∧ E (colour i) i ≤ E (colour i) (i+1) ^ 2)
    (hlaunch : ∀ i < length, regular i → ratio i ≤ 1 → U ^ N i ≤ E (colour i) (i+1) ^ m i)
    {i j : ℕ} (hij : i < j) (hj : j < length) (hc : colour j = colour i)
    (hr : regular i) (hb : ratio i ≤ 1) : 1 < ratio j := by
  let c := colour i
  let d (t : ℕ) := if c = colour t then ratio t else U
  have hcj : c = colour j := hc.symm
  have H : 1 < d j := by
    apply later_ratio_gt_one length U (E c) d N m (fun t => regular t ∧ c = colour t)
      hU hN hm hslope _ _ hij hj ⟨hr,rfl⟩ (by simpa [d,c] using hb)
    · intro t ht he hg
      by_cases h : c = colour t
      · simpa only [d, h, ite_true] using hcone t ht (h ▸ he) (h ▸ hg)
      · simp only [d, ite_eq_right h, hkeep t ht c h]
        exact ⟨hU, by simpa only [pow_two] using le_mul_of_one_le_right zero_le he.le⟩
    · intro t ht htreg hsmall
      obtain ⟨hr', hc'⟩ := htreg
      rw [hc']
      exact hlaunch t ht hr' (by simpa [d, hc'] using hsmall)
  simpa [d,hcj] using H

/-- The exceptional transverse forms account for at most s−1 indices.
Among all other nonpolar ratios the map to the two colours is injective. -/
theorem nonpolar_card_two_colours {s : ℕ} (T : Finset ℕ) (colour : ℕ → Bool)
    (size form : ℕ → Γ) (U : Γ) (hex : (T.filter (fun i => form i < U)).card < s)
    (hlater : ∀ i ∈ T, ∀ j ∈ T, i < j → colour j = colour i → U ≤ form i →
      size i ≤ 1 → 1 < size j) : (T.filter (fun i => size i ≤ 1)).card < s + 2 := by
  classical
  let exc := T.filter (fun i => form i < U)
  let bad := T.filter (fun i => size i ≤ 1)
  let large := bad \ exc
  have hmem {i : ℕ} (hi : i ∈ large) : i ∈ T ∧ size i ≤ 1 ∧ U ≤ form i := by
    obtain ⟨hb,he⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hT, hs⟩ := Finset.mem_filter.mp hb
    exact ⟨hT, hs, le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨hT,h⟩)⟩
  have hinj : Set.InjOn colour (large : Set ℕ) := by
    intro i hi j hj hc
    obtain ⟨hiT,hi',hiU⟩ := hmem hi
    obtain ⟨hjT,hj',hjU⟩ := hmem hj
    exact le_antisymm (le_of_not_gt fun h => hi'.not_gt (hlater j hjT i hiT h hc hjU hj'))
      (le_of_not_gt fun h => hj'.not_gt (hlater i hiT j hjT h hc.symm hiU hi'))
  have htwo : large.card ≤ 2 := by
    simpa using Finset.card_le_card_of_injOn colour
      (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hinj
  have hsub : bad ⊆ exc ∪ large := by
    intro i hi
    by_cases h : i ∈ exc
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  change exc.card < s at hex
  change bad.card < s + 2
  omega

/-- The s+2 weighted blocks generate a subalgebra over which the finite
stage is finite. The two endpoint projections are allowed to differ. -/
theorem finite_two_endpoint_projection [Algebra k K] {s length : ℕ} (A : Subalgebra k K)
    [Algebra.FiniteType k A] (u : Fin s → A) (θ : ℕ → k)
    (hθ : Set.InjOn θ (Finset.range length)) (colour : ℕ → Bool)
    (e : Bool → ℕ → A) (y : ℕ → A) (N m : ℕ → ℕ)
    (hstage : ∀ c i, i < length → Algebra.IsIntegral (Algebra.adjoin k (insert (e c i) (Set.range u))) A)
    (hkeep : ∀ i < length, ∀ c, c ≠ colour i → e c (i+1) = e c i)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) →
      (∃ x : A, (x : K) ∉ W) → ∀ i < length, OrdinaryValueStep W.valuation
        (e (colour i) i : K) (e (colour i) (i+1) : K) (y i : K)
        (transverseForm (algebraMap k K) (θ i) (fun j => (u j : K)))
        (transverseMaximum W.valuation (fun j => (u j : K))) (N i) (m i))
    (hslope : ∀ i, i+1 < length → m i * N (i+1) * 4 ≤ N i * m (i+1))
    (B : Fin (s+2) → Finset ℕ) (hB : ∀ b, B b ⊆ Finset.range length)
    (hne : ∀ b, (B b).Nonempty) (hdis : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (wt : Fin (s+2) → ℕ → ℕ) (hw : ∀ b, ∀ i ∈ B b, 0 < wt b i)
    (scalar : Fin (s+2) → k) (hscalar : ∀ b, scalar b ≠ 0) :
    Module.Finite (Algebra.adjoin k (Set.range (weightedBlock A y B wt scalar))) A := by
  classical
  apply finite_over_blocks_of_valuation_detection
  intro W hk hmiss
  let v := W.valuation
  let U := transverseMaximum v (fun j => (u j : K))
  let L (i : ℕ) := transverseForm (algebraMap k K) (θ i) (fun j => (u j : K))
  have hU : 1 ≤ U := le_max_left ..
  have hconst (c : k) : v (algebraMap k K c) ≤ 1 := (W.valuation_le_one_iff _).mpr (hk c)
  have hu (j : Fin s) : v (u j : K) ≤ U := le_transverseMaximum v (fun j : Fin s => (u j : K)) j
  have hL (i : ℕ) : v (L i) ≤ U := transverseForm_le _ v hconst _ _ U hu
  let E (c : Bool) (i : ℕ) := v (e c i : K)
  let Y (i : ℕ) := v (y i : K)
  have hcone (i) (hi : i < length) (he : 1 < E (colour i) i)
      (hg : U ^ (4*N i) ≤ E (colour i) i ^ m i) :
      1 < Y i ∧ E (colour i) i ≤ E (colour i) (i+1) ^ 2 := by
    let t := step W hk hmiss i hi
    dsimp only [E,Y] at he hg ⊢
    rw [t.endpoint] at he hg ⊢
    exact (ordinary_cone v t.slots t.coeff id hU (hL i) t.coefficientDegree_lt.le
      t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le
      (t.endpoint ▸ t.coefficient_bound) t.equation he hg).2
  have hcount : ((Finset.range length).filter (fun i => Y i ≤ 1)).card < s+2 := by
    rcases hU.eq_or_lt with h | hpos
    · have he (c : Bool) (i : ℕ) (hi : i < length) : 1 < E c i := by
        by_contra! hbad
        obtain ⟨x,hx⟩ := hmiss
        apply hx
        apply stage_mem_of_integral_coordinates A _ (hstage c i hi) W hk _ x
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | ⟨j,rfl⟩
        · exact (W.valuation_le_one_iff _).mp hbad
        · exact (W.valuation_le_one_iff _).mp ((hu j).trans_eq h.symm)
      have hnone : (Finset.range length).filter (fun i => Y i ≤ 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hbad⟩ := Finset.mem_filter.mp hi
        have hi' := Finset.mem_range.mp hi
        have hh := he (colour i) i hi'
        exact hbad.not_gt (hcone i hi' hh (by
          simpa only [← h, one_pow] using one_le_pow₀ hh.le (n := m i))).1
      simp [hnone]
    · apply nonpolar_card_two_colours _ colour Y (fun i => v (L i)) U
        (exceptional_transverse_card_lt _ v hconst θ _ (zero_lt_one.trans hpos)
          (transverseMaximum_attained _ _ hpos) _ hθ)
      intro i _ j hj hij hc hi hbad
      apply later_ratio_of_same_colour colour E Y N m (fun i => U ≤ v (L i)) hpos
        (fun t ht => Nat.zero_le _ |>.trans_lt (step W hk hmiss t ht).coefficientDegree_lt)
        (fun t ht => Nat.zero_le _ |>.trans_lt (step W hk hmiss t ht).slotMax_lt)
        hslope (fun t ht c hc => congrArg (fun a : A => v (a : K)) (hkeep t ht c hc)) hcone _
        hij (Finset.mem_range.mp hj) hc hi hbad
      intro t ht hreg hratio
      let d := step W hk hmiss t ht
      exact ordinary_launch v d.slots d.coeff id hpos (le_antisymm (hL t) hreg)
        d.coefficientDegree_lt d.transverseDegree_le (d.endpoint ▸ d.coefficient_bound) d.equation hratio
  obtain ⟨b,hb⟩ := exists_weighted_block_pole v (fun i => (y i : K)) _ hcount B hB hne hdis wt hw
  refine ⟨b, fun h => hb.not_ge ?_⟩
  have hb' := (W.valuation_le_one_iff _).mpr h
  simpa [weightedBlock, SubmonoidClass.coe_finsetProd, value_of_nonzero_constant _ v hconst (hscalar b), v] using hb'

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
