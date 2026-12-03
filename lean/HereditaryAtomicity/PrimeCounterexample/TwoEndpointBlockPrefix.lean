import HereditaryAtomicity.PrimeCounterexample.MixedBlockProjection
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

/-! # Two-colour block projection directly on the mixed union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

open MixedProjection
variable {k D K : Type*} [Field k] [CommRing D] [Field K] [Algebra k D] [Algebra k K]

/-- Every element of the infinite union is integral over the first s+2
ordered blocks. Missing either endpoint-and-transverse projection in a
valuation ring forces one of these blocks to have a pole. -/
theorem integral_block_prefix (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (f : D →ₐ[k] K) (hf : Function.Injective f)
    {s : ℕ} (u : Fin s → D) (θ : ℕ → k) (hθ : Function.Injective θ)
    (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) (N m : ℕ → ℕ)
    (seed : ∀ c, Algebra.IsIntegral (Algebra.adjoin k (insert (e c 0) (Set.range u))) D)
    (keep : ∀ i c, c ≠ colour i → e c (i+1) = e c i)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) → ∀ i,
      OrdinaryValueStep W.valuation (f (e (colour i) i)) (f (e (colour i) (i+1))) (f (y i))
        (transverseForm (algebraMap k K) (θ i) (fun j => f (u j)))
        (transverseMaximum W.valuation (fun j => f (u j))) (N i) (m i))
    (slope : ∀ i, m i * N (i+1) * 4 ≤ N i * m (i+1))
    {r : ℕ} (b : ℕ → BoundedRatioBlock k r) (ordered : BoundedRatioBlock.Ordered b) :
    Algebra.IsIntegral (BoundedRatioBlock.prefixRing b y (s+2)) D := by
  classical
  have endpoint (c : Bool) (i : ℕ) : Algebra.IsIntegral (Algebra.adjoin k (insert (e c i) (Set.range u))) D := by
    induction i with
    | zero => exact seed c
    | succ i ih =>
      by_cases hc : c = colour i
      · rw [hc] at ih ⊢
        apply integral_over_coordinates_of_detection f hf
        intro W hk hG z
        let v := W.valuation
        have hx : v (f (e (colour i) (i+1))) ≤ 1 := (W.valuation_le_one_iff _).mpr (hG _ (Set.mem_insert _ _))
        have hu j : v (f (u j)) ≤ 1 := (W.valuation_le_one_iff _).mpr (hG _ (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
        have hU : transverseMaximum v (fun j => f (u j)) = 1 := max_eq_left (Finset.sup_le fun j _ => hu j)
        have he : v (f (e (colour i) i)) ≤ 1 := by
          by_contra! h
          have t := step W hk i
          have htail := transverseForm_le (algebraMap k K) v (fun c => (W.valuation_le_one_iff _).mpr (hk c))
            (θ i) (fun j => f (u j)) 1 hu
          have hxy : 1 < v (f (e (colour i) (i+1)) * f (y i)) := t.endpoint ▸ h
          have hcoeff (j) (hj : j ∈ t.slots) :
              v (t.coeff j) ≤ max (v (f (e (colour i) (i+1)) * f (y i))) 1 ^ t.coefficientDegree := by
            simpa only [← t.endpoint, ← hU] using t.coefficient_bound j hj
          have hh := ordinary_cone v t.slots t.coeff id (U := 1) le_rfl htail t.coefficientDegree_lt.le
            t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le hcoeff t.equation hxy
            (by simpa only [one_pow] using one_le_pow_of_one_le' hxy.le (m i))
          exact hxy.not_ge (hh.2.2.trans (pow_le_one₀ zero_le hx))
        obtain ⟨d,hd⟩ := exists_degree_of_integral_coordinates f _ (ih.isIntegral z)
        apply (W.valuation_le_one_iff _).mp
        have hcoord : ∀ a ∈ insert (e (colour i) i) (Set.range u), v (f a) ≤ 1 := by
          rintro a (rfl | ⟨j,rfl⟩)
          · exact he
          · exact hu j
        simpa only [one_pow] using hd W 1 le_rfl hk hcoord
      · rw [keep i c hc]
        exact ih
  apply integral_block_closure_of_algebraic_constants p k
  apply integral_over_coordinates_of_detection f hf
  intro W hk hblock z
  by_contra hz
  let v := W.valuation
  let U := transverseMaximum v (fun j => f (u j))
  let L (i : ℕ) := transverseForm (algebraMap k K) (θ i) (fun j => f (u j))
  let length := (Finset.univ.sup (fun a : Fin (s+2) => (b a).support.sup id)) + 1
  have hsupport (a : Fin (s+2)) : (b a).support ⊆ Finset.range length := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans
      (Finset.le_sup (f := fun a : Fin (s+2) => (b a).support.sup id) (Finset.mem_univ a))))
  have hU : 1 ≤ U := le_max_left ..
  have hconst (c : k) : v (algebraMap k K c) ≤ 1 := (W.valuation_le_one_iff _).mpr (hk c)
  have hu (j : Fin s) : v (f (u j)) ≤ U := le_transverseMaximum v (fun j : Fin s => (f (u j))) j
  have hL (i : ℕ) : v (L i) ≤ U := transverseForm_le _ v hconst _ _ U hu
  let E (c : Bool) (i : ℕ) := v (f (e c i))
  let Y (i : ℕ) := v (f (y i))
  have hcone (i) (_hi : i < length) (he : 1 < E (colour i) i)
      (hg : U ^ (4*N i) ≤ E (colour i) i ^ m i) :
      1 < Y i ∧ E (colour i) i ≤ E (colour i) (i+1) ^ 2 := by
    let t := step W hk i
    dsimp only [E,Y] at he hg ⊢
    rw [t.endpoint] at he hg ⊢
    exact (ordinary_cone v t.slots t.coeff id hU (hL i) t.coefficientDegree_lt.le
      t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le
      (t.endpoint ▸ t.coefficient_bound) t.equation he hg).2
  have hcount : ((Finset.range length).filter (fun i => Y i ≤ 1)).card < s+2 := by
    rcases hU.eq_or_lt with h | hpos
    · have he (c : Bool) (i : ℕ) : 1 < E c i := by
        by_contra! hbad
        obtain ⟨d,hd⟩ := exists_degree_of_integral_coordinates f _ ((endpoint c i).isIntegral z)
        apply hz
        apply (W.valuation_le_one_iff _).mp
        have hcoord : ∀ a ∈ insert (e c i) (Set.range u), v (f a) ≤ 1 := by
          rintro a (rfl | ⟨j,rfl⟩)
          · exact hbad
          · exact (hu j).trans_eq h.symm
        simpa only [one_pow] using hd W 1 le_rfl hk hcoord
      have hnone : (Finset.range length).filter (fun i => Y i ≤ 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hbad⟩ := Finset.mem_filter.mp hi
        have hi' := Finset.mem_range.mp hi
        have hh := he (colour i) i
        exact hbad.not_gt (hcone i hi' hh (by
          simpa only [← h, one_pow] using one_le_pow₀ hh.le (n := m i))).1
      simp [hnone]
    · apply nonpolar_card_two_colours _ colour Y (fun i => v (L i)) U
        (exceptional_transverse_card_lt _ v hconst θ _ (zero_lt_one.trans hpos)
          (transverseMaximum_attained _ _ hpos) _ hθ.injOn)
      intro i _ j hj hij hc hi hbad
      apply later_ratio_of_same_colour colour E Y N m (fun i => U ≤ v (L i)) hpos
        (fun t _ => Nat.zero_le _ |>.trans_lt (step W hk t).coefficientDegree_lt)
        (fun t _ => Nat.zero_le _ |>.trans_lt (step W hk t).slotMax_lt)
        (fun i _ => slope i) (fun t _ c hc => congrArg (fun a : D => v (f a)) (keep t c hc)) hcone _
        hij (Finset.mem_range.mp hj) hc hi hbad
      intro t _ hreg hratio
      let d := step W hk t
      exact ordinary_launch v d.slots d.coeff id hpos (le_antisymm (hL t) hreg)
        d.coefficientDegree_lt d.transverseDegree_le (d.endpoint ▸ d.coefficient_bound) d.equation hratio
  obtain ⟨a,ha⟩ := exists_weighted_block_pole v (fun i => f (y i)) _ hcount
    (fun a : Fin (s+2) => (b a).support) hsupport (fun a => (b a).nonempty)
    (fun a d h => ordered.disjoint (Fin.val_ne_of_ne h)) (fun a => (b a).exponent)
    (fun a j hj => ((b a).bounded j hj).1)
  have hi := (W.valuation_le_one_iff _).mpr (hblock _ (Set.mem_range_self a))
  exact ha.not_ge (by simpa only [BoundedRatioBlock.value, CharTwoCounterexample.ratioBlock,
    map_mul, map_prod, map_pow, AlgHom.commutes, value_of_nonzero_constant _ v hconst (b a).scalar_ne,
    one_mul, v] using hi)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
