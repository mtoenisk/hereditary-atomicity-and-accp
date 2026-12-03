import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPointSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointReturn

/-! # Frobenius return from the marked endpoint equations

Compatible roots of the finitely many endpoint power generators can be
taken in the ambient algebraic closure during the valuation test. The
resulting integral projection is for the entire union and its original
ratio blocks.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection

open MixedProjection TwoEndpointProjection Filter CharTwoCounterexample
open scoped Classical

variable {k D K : Type*} [Field k] [CommRing D] [Field K] [IsAlgClosed K] [Algebra k D] [Algebra k K]

/-- Any s+1 disjoint ordered weighted blocks give an integral projection of
the union, using its actual marked value steps and reverse projections. -/
theorem integral_marked_block_prefix (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (f : D →ₐ[k] K) (hf : Function.Injective f)
    {s ℓ : ℕ} (hℓ : 0 < ℓ) (u : Fin s → D) (θ : ℕ → k) (hθ : Function.Injective θ)
    (H y : ℕ → D) (N m : ℕ → ℕ) (hy : ∀ i, y i ≠ 0)
    (hrec : ∀ i, H i = H (i+1) * y i ^ ℓ)
    (endpoint : ∀ i, Algebra.IsIntegral (Algebra.adjoin k (insert (H i) (Set.range u))) D)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) → ∀ i,
      MarkedStep W.valuation (f (H (i+1))) (f (y i))
        (transverseForm (algebraMap k K) (θ i) (fun j => f (u j)))
        (transverseMaximum W.valuation (fun j => f (u j))) ℓ (N i) (m i))
    (slope : ∀ i, m i * N (i+1) * 4 ≤ N i * m (i+1))
    {r : ℕ} (b : ℕ → BoundedRatioBlock k r) (ordered : BoundedRatioBlock.Ordered b) :
    Algebra.IsIntegral (BoundedRatioBlock.prefixRing b y (s+1)) D := by
  classical
  apply integral_block_closure_of_algebraic_constants p k
  apply integral_over_coordinates_of_detection f hf
  intro W hk hblock z
  by_contra hz
  let U := transverseMaximum W.valuation (fun j => f (u j))
  let length := (Finset.univ.sup (fun a : Fin (s+1) => (b a).support.sup id)) + 1
  have hsupport (a : Fin (s+1)) : (b a).support ⊆ Finset.range length := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans
      (Finset.le_sup (f := fun a : Fin (s+1) => (b a).support.sup id) (Finset.mem_univ a))))
  obtain ⟨e,hpower,hsplit⟩ := compatible_roots (fun i => f (H i)) (fun i => f (y i)) hℓ
    (fun i _ => (map_ne_zero_iff _ hf).mpr (hy i)) (fun i _ => by rw [hrec i,map_mul,map_pow])
    (N := length)
  have hvertical (h : U = 1) (i : ℕ) (hi : i < length) : 1 < W.valuation (e i) := by
    by_contra! he
    obtain ⟨d,hd⟩ := exists_degree_of_integral_coordinates f _ ((endpoint i).isIntegral z)
    apply hz
    apply (W.valuation_le_one_iff _).mp
    have hcoord : ∀ a ∈ insert (H i) (Set.range u), W.valuation (f a) ≤ 1 := by
      rintro a (rfl | ⟨j,rfl⟩)
      · rw [← hpower i hi.le,map_pow]
        exact pow_le_one₀ zero_le he
      · exact (le_transverseMaximum W.valuation (fun j => f (u j)) j).trans_eq h
    simpa only [one_pow] using hd W 1 le_rfl hk hcoord
  obtain ⟨a,ha⟩ := mixed_blocks_detect_pole (algebraMap k K) W.valuation
    (fun c => (W.valuation_le_one_iff _).mpr (hk c)) (fun j => f (u j)) θ hθ.injOn
    e (fun i => f (y i)) N m U (le_max_left _ _)
    (le_transverseMaximum _ _) (transverseMaximum_attained _ _) hvertical
    (fun i hi => (step W hk i).ordinary hℓ (hpower _ hi) (hsplit _ hi))
    (fun i _ => slope i) (fun a => (b a).support) hsupport
    (fun a => (b a).nonempty) (fun a d h => ordered.disjoint (Fin.val_ne_of_ne h))
    (fun a => (b a).exponent) (fun a j hj => ((b a).bounded j hj).1)
    (fun a => (b a).scalar) (fun a => (b a).scalar_ne)
  have hi := (W.valuation_le_one_iff _).mpr (hblock _ (Set.mem_range_self a))
  exact ha.not_ge (by simpa only [BoundedRatioBlock.value, CharTwoCounterexample.ratioBlock,
    map_mul, map_prod, map_pow, AlgHom.commutes] using hi)

/-- Marked block descent, the geometric collision bound, and eventual
protected pairs imply elementwise Frobenius return to every non-ACCP subring. -/
theorem marked_elementwise_return (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] [IsDomain D] [CharP D p] [Algebra (ZMod p) D]
    (f : D →ₐ[k] K) (hf : Function.Injective f) {s ℓ : ℕ} (hℓ : 0 < ℓ)
    (u : Fin s → D) (θ : ℕ → k) (hθ : Function.Injective θ)
    (H y : ℕ → D) (N m : ℕ → ℕ) (hy : ∀ i, y i ≠ 0)
    (hrec : ∀ i, H i = H (i+1) * y i ^ ℓ)
    (endpoint : ∀ i, Algebra.IsIntegral (Algebra.adjoin k (insert (H i) (Set.range u))) D)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) → ∀ i,
      MarkedStep W.valuation (f (H (i+1))) (f (y i))
        (transverseForm (algebraMap k K) (θ i) (fun j => f (u j)))
        (transverseMaximum W.valuation (fun j => f (u j))) ℓ (N i) (m i))
    (slope : ∀ i, m i * N (i+1) * 4 ≤ N i * m (i+1))
    (A : ℕ → Subring D) (hmono : Monotone A) (hcover : ∀ x : D, ∃ i, x ∈ A i)
    (hprior : ∀ j i, j < i → y j ∈ A i)
    (hcoll : ∀ (v : D →+* MixedPoints.Geometry p) (I : Finset ℕ),
      (I.filter (fun i => v (y i) = 0 ∧ v (H (i+1)) = 0)).card ≤ s)
    (hprotect : ∀ (v w : D →+* MixedPoints.Geometry p), ∀ᶠ i in atTop,
      Nonempty (ProtectedPair (k := k) (A i) v w i (y i)))
    (L : NonnegativeAdditiveLength D) (hpos : ∀ i, 0 < L.degree (y i))
    (hc : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (small : ∀ z : D, z ≠ 0 → 0 < L.degree z → HasSmallBlockDivisors L k y z)
    (B : Subring D) (hB : ¬ WfDvdMonoid B) (z : D) : ∃ n, z^(p^n) ∈ B := by
  apply elementwise_return_of_ordered_blocks p L y hc hpos small _ _ B hB z
  · intro r b ord
    exact ⟨s+1,integral_marked_block_prefix p f hf hℓ u θ hθ H y N m hy hrec endpoint step slope b ord⟩
  · intro r b ord v w same
    exact IdealEndpointPoints.separating_marked_blocks A hmono hcover H y hℓ hrec hprior b
      (fun _ _ hij => ord.disjoint hij) v w (hcoll v) (hprotect v w) same

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection
