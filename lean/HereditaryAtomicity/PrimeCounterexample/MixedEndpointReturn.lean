import HereditaryAtomicity.PrimeCounterexample.MixedBlockProjection
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedValue
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Frobenius return for one endpoint from the mixed ordinary rounds

The same tagged equations give an s+1-block finite projection and separate
the full geometric points after the reserved extensions of constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open MixedPoints MixedProjection Module TwoEndpointProjection CharTwoCounterexample
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D]
  {C : ℕ → IntermediateField (ZMod p) (Geometry p)} [Algebra (FinalConstants p C) D]

structure OrdinaryRounds {s : ℕ} (A : ℕ → Subring D) (e y : ℕ → D) (u : Fin s → D)
    (θ : ℕ → FinalConstants p C) (N : ℕ → ℕ) where
  round : (i : ℕ) → TaggedRound p C i (A i) (y i)
  old : ∀ i, ((round i).e : D) = e i
  next : ∀ i, (round i).x = e (i+1)
  rhs : ∀ i, ((round i).w : D) = MixedOrdinary.transverse (θ i) u ^ N i

/-- The data for the protected finite fibres, read on the finite stages over
the prime field. The scalars of the ratio blocks lie in their final union. -/
structure RegisteredRounds {s : ℕ} (A : ℕ → Subring D) (e y : ℕ → D) (u : Fin s → D)
    (θ : ℕ → FinalConstants p C) (N : ℕ → ℕ) extends OrdinaryRounds A e y u θ N where
  increasing : Monotone C
  finiteConstants : ∀ n, FiniteDimensional (ZMod p) (C n)
  mono : Monotone A
  cover : ∀ z : D, ∃ i, z ∈ A i
  seedCount : ℕ
  seed : Fin seedCount → A 0
  generate : Algebra.adjoin ℤ (Set.range seed) = ⊤
  finite : ∀ i, (Subring.inclusion (mono (Nat.zero_le i))).Finite
  prior : ∀ j i, j < i → y j ∈ A i
  irreducible : ∀ i z, z ∈ markedPoints p A mono seed generate finite i →
    Irreducible (fibre p C (round i) (coordinates p C (round i) {z}) (labelPoint p C (round i) z))
  large : ∀ i, finrank (C i) (coordinates p C (round i) (markedPoints p A mono seed generate finite i)) *
    (i * ((round i).m + (round i).H)) < (round i).n
  reserved : ∀ i n, i ≤ n → let q := relativeDegree (increasing (Nat.le_succ n))
    q.Prime ∧ q ∉ (finrank (C i) (reserveField p C (round i)
      (markedPoints p A mono seed generate finite i))).primeFactors
  avoid : ∀ i, ((round i).c₀ : Geometry p) ∉ excludedTransverseValues (s := s)
    (fun j => (θ j : Geometry p)) N (fun j => ((round j).c₀ : Geometry p)) i

variable {s : ℕ} {A : ℕ → Subring D} {e y : ℕ → D} {u : Fin s → D}
  {θ : ℕ → FinalConstants p C} {N : ℕ → ℕ}

theorem OrdinaryRounds.recurrence (T : OrdinaryRounds A e y u θ N) (i : ℕ) : e i = e (i+1) * y i :=
  (T.old i).symm.trans ((T.round i).split.symm.trans (congrArg (· * y i) (T.next i)))

theorem RegisteredRounds.separates (T : RegisteredRounds A e y u θ N)
    {r : ℕ} (b : ℕ → BoundedRatioBlock (FinalConstants p C) r)
    (order : BoundedRatioBlock.Ordered b) (f g : D →+* Geometry p)
    (h : ∀ n, f ((b n).value y) = g ((b n).value y)) : f = g :=
  full_points_agree p C T.increasing T.finiteConstants A T.mono T.cover T.seed T.generate T.finite
    (fun _ => false) (fun t i => if t then e 0-1 else e i) y (one_endpoint_recurrence e y T.toOrdinaryRounds.recurrence)
    T.prior T.round T.irreducible T.large T.reserved b (fun _ _ hij => order.disjoint hij) f g θ N u
    T.next T.rhs T.avoid h

/-- Each actual tagged round defines the local equation used in the
valuation test. Only the old generators need a preassigned integer bound. -/
def OrdinaryRounds.valueStep (T : OrdinaryRounds A e y u θ N)
    {K : Type*} [Field K] [Algebra (FinalConstants p C) K]
    (f : D →ₐ[FinalConstants p C] K) (W : ValuationSubring K)
    (hk : ∀ c : FinalConstants p C, algebraMap (FinalConstants p C) K c ∈ W)
    (i d : ℕ) (hd : d < N i) (hdm : 4*d ≤ (T.round i).m)
    (hHm : 2*(T.round i).H < (T.round i).m) (hNm : N i ≤ (T.round i).m)
    (hmn : (T.round i).m ≤ (T.round i).n)
    (ha : ∀ j ∈ (T.round i).slots, W.valuation (f ((T.round i).a j : D)) ≤ max
      (W.valuation (f (e i))) (transverseMaximum W.valuation (fun j => f (u j))) ^ d) :
    OrdinaryValueStep W.valuation (f (e i)) (f (e (i+1))) (f (y i))
      (transverseForm (algebraMap (FinalConstants p C) K) (θ i) (fun j => f (u j)))
      (transverseMaximum W.valuation (fun j => f (u j))) (N i) (T.round i).m := by
  let a := T.round i
  let φ := algebraMap (FinalConstants p C) K
  let c := toFinal p C i
  apply ordinaryValueStep_of_tagged W.valuation φ (fun z => (W.valuation_le_one_iff _).mpr (hk z))
    a.slots (fun j => f (a.a j : D)) (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)
    (le_max_left _ _) _ _ ha a.slotBound a.markerBound hd hdm hHm hNm hmn
  · rw [← map_mul, ← T.recurrence]
  · have heq := congrArg f a.ordinary
    have htail (t) : f ((oldTagged a.slots (fun j => (a.a j : D))
        ((MixedOrdinary.cubic (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)).map
          (algebraMap (FinalConstants p C) D))).eval t) =
        (oldTagged a.slots (fun j => f (a.a j : D))
          ((MixedOrdinary.cubic (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)).map φ)).eval (f t) := by
      simp [oldTagged,MixedOrdinary.cubic,Polynomial.eval_finsetSum,φ]
    have hform : f (MixedOrdinary.transverse (θ i) u) =
        transverseForm φ (θ i) (fun j => f (u j)) := by
      simp [MixedOrdinary.transverse,transverseForm,φ]
    simpa only [map_add,map_pow,htail,T.next,T.rhs,hform,a,c] using heq

/-- Every bad subring receives powers of every element of the actual union.
The point and finite projection proofs both use the selected ordinary rounds. -/
theorem OrdinaryRounds.elementwise_return_of_separates (T : OrdinaryRounds A e y u θ N)
    [IsDomain D] [CharP D p] [Algebra (ZMod p) D]
    {K : Type*} [Field K] [Algebra (FinalConstants p C) K] (f : D →ₐ[FinalConstants p C] K)
    (hf : Function.Injective f) (hθ : Function.Injective θ)
    (hint : ∀ i, Algebra.IsIntegral (Algebra.adjoin (FinalConstants p C) (insert (e i) (Set.range u))) D)
    (d : ℕ → ℕ) (hd : ∀ i, d i < N i) (hdm : ∀ i, 4*d i ≤ (T.round i).m)
    (hHm : ∀ i, 2*(T.round i).H < (T.round i).m) (hNm : ∀ i, N i ≤ (T.round i).m)
    (hmn : ∀ i, (T.round i).m ≤ (T.round i).n)
    (ha : ∀ (W : ValuationSubring K), (∀ c : FinalConstants p C, algebraMap (FinalConstants p C) K c ∈ W) →
      ∀ i j, j ∈ (T.round i).slots → W.valuation (f ((T.round i).a j : D)) ≤ max
        (W.valuation (f (e i))) (transverseMaximum W.valuation (fun j => f (u j))) ^ d i)
    (slope : ∀ i, (T.round i).m * N (i+1) * 4 ≤ N i * (T.round (i+1)).m)
    (L : NonnegativeAdditiveLength D) (hy : ∀ i, 0 < L.degree (y i))
    (hc : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (small : ∀ z : D, z ≠ 0 → 0 < L.degree z → HasSmallBlockDivisors L (FinalConstants p C) y z)
    (sep : ∀ {r : ℕ} (b : ℕ → BoundedRatioBlock (FinalConstants p C) r), BoundedRatioBlock.Ordered b →
      ∀ f g : D →+* Geometry p, (∀ i, f ((b i).value y) = g ((b i).value y)) → f = g)
    (S : Subring D) (hS : ¬ WfDvdMonoid S) (z : D) : ∃ n, z^(p^n) ∈ S := by
  apply elementwise_return_of_ordered_blocks p L y hc hy small _ sep S hS z
  intro r b hb
  exact ⟨s+1,integral_block_prefix p f hf u θ hθ e y N (fun i => (T.round i).m) hint
    (fun W hk i => T.valueStep f W hk i (d i) (hd i) (hdm i) (hHm i) (hNm i) (hmn i)
      (ha W hk i)) slope b hb⟩

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints
