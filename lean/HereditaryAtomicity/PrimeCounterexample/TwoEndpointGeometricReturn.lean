import HereditaryAtomicity.PrimeCounterexample.TwoEndpointBlockPrefix
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFactorization
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Frobenius return on the alternating mixed tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run

open CharTwoCounterexample MixedPoints MixedSpecialization MixedProjection TwoEndpointProjection Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {Ω σ : Type*} [Field Ω]
    {field : σ → IntermediateField (ZMod p) (Geometry p)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop}
    (T : Run field view eligible p (Geometry p))

abbrev constantFields (i : ℕ) := field (T.stage i)

local notation "C" => T.constantFields
local notation "k" => FinalConstants p C
local notation "colour" => TwoEndpointProjection.alternatingColour

/-- Finite maps at successive actual transitions give a finite map from the
initial arithmetic subring to every marked stage of the point schedule. -/
theorem finite_seed_maps (h : ∀ i, (Subring.inclusion (T.ordinary i).le).Finite) (j : ℕ) :
    (Subring.inclusion (T.subring_mono (Nat.zero_le j))).Finite := by
  have hraw : (Subring.inclusion (T.mono (Nat.zero_le j))).Finite := by
    induction j with
    | zero => exact RingHom.Finite.of_surjective _ Function.surjective_id
    | succ i ih => exact (h i).comp ih
  let f := (T.equiv 0).toRingHom
  let g := (T.equiv j).toRingHom
  let a := Subring.inclusion (T.mono (Nat.zero_le j))
  let b := Subring.inclusion (T.subring_mono (Nat.zero_le j))
  have e : b.comp f = g.comp a := RingHom.ext fun _ => rfl
  apply RingHom.Finite.of_comp_finite (f := f)
  change (b.comp f).Finite
  rw [e]
  exact (RingHom.Finite.of_surjective _ (T.equiv j).surjective).comp hraw

/-- The same ordinary tags used for protected point comparison give the
valuation step on each active colour. The two seed projections propagate
along the tower. This yields elementwise Frobenius return for every
non-ACCP subring of the actual union. -/
theorem geometric_return [CharP T.domain p] [Algebra (ZMod p) T.domain] [Algebra k T.domain]
    {K : Type*} [Field K] [Algebra k K] (f : T.domain →ₐ[k] K) (hf : Function.Injective f)
    (hfin : ∀ n, FiniteDimensional (ZMod p) (C n))
    {ρ : Type*} [Fintype ρ] (a : ρ → T.subring 0) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hfinite : ∀ i, (Subring.inclusion (T.ordinary i).le).Finite)
    (round : (i : ℕ) → TaggedRound p C i (T.subring i) (T.y i))
    (hirr : ∀ i u, u ∈ markedPoints p T.subring T.subring_mono a hgen (T.finite_seed_maps hfinite) i →
      Irreducible (fibre p C (round i) (coordinates p C (round i) {u}) (labelPoint p C (round i) u)))
    (hsize : ∀ i, finrank (C i) (coordinates p C (round i) (markedPoints p T.subring T.subring_mono a hgen (T.finite_seed_maps hfinite) i)) *
      (i * ((round i).m + (round i).H)) < (round i).n)
    (hreserve : ∀ i n, i ≤ n → let q := relativeDegree (T.constants (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C i) (reserveField p C (round i)
        (markedPoints p T.subring T.subring_mono a hgen (T.finite_seed_maps hfinite) i))).primeFactors)
    {s : ℕ} (θ : ℕ → k) (hθ : Function.Injective θ) (N : ℕ → ℕ) (u : Fin s → T.domain)
    (hsucc : ∀ i, (round i).x = T.ep (i+1) (colour i))
    (hw : ∀ i, ((round i).w : T.domain) = MixedOrdinary.transverse (θ i) u ^ N i)
    (avoid : ∀ i, ((round i).c₀ : Geometry p) ∉ excludedTransverseValues (s := s)
      (fun j => (θ j : Geometry p)) N (fun j => ((round j).c₀ : Geometry p)) i)
    (hdiff : (T.atStage 0).endpoint true = (T.atStage 0).endpoint false-1)
    (seed : ∀ c, Algebra.IsIntegral (Algebra.adjoin k (insert (T.ep 0 c) (Set.range u))) T.domain)
    (step : ∀ (W : ValuationSubring K), (∀ z : k, algebraMap k K z ∈ W) → ∀ i,
      OrdinaryValueStep W.valuation (f (T.ep i (colour i))) (f (T.ep (i+1) (colour i))) (f (T.y i))
        (transverseForm (algebraMap k K) (θ i) (fun j => f (u j)))
        (transverseMaximum W.valuation (fun j => f (u j))) (N i) (round i).m)
    (slope : ∀ i, (round i).m * N (i+1) * 4 ≤ N i * (round (i+1)).m)
    (L : NonnegativeAdditiveLength T.domain)
    (hconst : ∀ x : T.domain, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hy : ∀ i, 0 < L.degree (T.y i))
    (hsmall : ∀ x : T.domain, x ≠ 0 → 0 < L.degree x → HasSmallBlockDivisors L k T.y x)
    (S : Subring T.domain) (hS : ¬ WfDvdMonoid S) (v : T.domain) : ∃ n : ℕ, v^(p^n) ∈ S := by
  let e := fun c i => T.ep i c
  have keep (i c) (hc : c ≠ colour i) : e c (i+1) = e c i := T.keep i hc
  have sd : e false 0 - e true 0 = 1 := by
    change T.inc 0 _ - T.inc 0 _ = 1
    rw [hdiff,map_sub,map_one]; abel
  have hrec : TwoEndpointProjection.EndpointRecurrence colour e T.y := ⟨T.split,fun c i => keep i c,sd⟩
  apply elementwise_return_of_ordered_blocks p L T.y hconst hy hsmall _ _ S hS v
  · intro R b hb
    exact ⟨s+2, TwoEndpointProjection.integral_block_prefix p f hf u θ hθ colour e T.y N
      (fun i => (round i).m) seed keep step slope b hb⟩
  · intro R b hb l r hagree
    apply full_points_agree p C T.constants hfin T.subring T.subring_mono _ a hgen (T.finite_seed_maps hfinite) colour e
      T.y hrec _ round hirr hsize hreserve b (fun j l h => hb.disjoint h) l r θ N u hsucc hw avoid hagree
    · intro z
      obtain ⟨j,hj⟩ := T.covers {z}
      exact ⟨j,hj z (Finset.mem_singleton_self z)⟩
    · intro j i h
      exact T.subring_mono h ⟨(T.atStage (j+1)).ratio,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run
