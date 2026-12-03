import HereditaryAtomicity.PrimeCounterexample.MixedTaggedValue
import HereditaryAtomicity.PrimeCounterexample.MixedProtectedComparison

/-! # A selected tagged round as a valuation step at either endpoint -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedPoints.TaggedRound

open MixedProjection TwoEndpointProjection

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D]
    {C : ℕ → IntermediateField (ZMod p) (AlgebraicClosure (ZMod p))} [Algebra (FinalConstants p C) D]
    {A : Subring D} {y : D} {i : ℕ} (a : TaggedRound p C i A y)

/-- The incoming and outgoing endpoints need only be those of the current
colour. The valuation inequality for the old affine generators is the sole
coefficient estimate, independent of all other colours. -/
def valueStep {K : Type*} [Field K] [Algebra (FinalConstants p C) K]
    (f : D →ₐ[FinalConstants p C] K) (W : ValuationSubring K)
    (hk : ∀ z : FinalConstants p C, algebraMap (FinalConstants p C) K z ∈ W)
    {s : ℕ} (u : Fin s → D) (θ : FinalConstants p C) {N d : ℕ}
    (hrhs : (a.w : D) = MixedOrdinary.transverse θ u ^ N)
    (hd : d < N) (hdm : 4*d ≤ a.m) (hHm : 2*a.H < a.m) (hNm : N ≤ a.m) (hmn : a.m ≤ a.n)
    (ha : ∀ j ∈ a.slots, W.valuation (f (a.a j : D)) ≤ max
      (W.valuation (f (a.e : D))) (transverseMaximum W.valuation (fun j => f (u j))) ^ d) :
    OrdinaryValueStep W.valuation (f (a.e : D)) (f a.x) (f y)
      (transverseForm (algebraMap (FinalConstants p C) K) θ (fun j => f (u j)))
      (transverseMaximum W.valuation (fun j => f (u j))) N a.m := by
  let φ := algebraMap (FinalConstants p C) K
  let c := toFinal p C i
  apply ordinaryValueStep_of_tagged W.valuation φ (fun z => (W.valuation_le_one_iff _).mpr (hk z))
    a.slots (fun j => f (a.a j : D)) (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)
    (le_max_left _ _) _ _ ha a.slotBound a.markerBound hd hdm hHm hNm hmn
  · rw [← map_mul,a.split]
  · have heq := congrArg f a.ordinary
    have htail (t) : f ((oldTagged a.slots (fun j => (a.a j : D))
        ((MixedOrdinary.cubic (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)).map
          (algebraMap (FinalConstants p C) D))).eval t) =
        (oldTagged a.slots (fun j => f (a.a j : D))
          ((MixedOrdinary.cubic (c a.c₀) (c a.c₁) (c a.c₂) (c a.c₃)).map φ)).eval (f t) := by
      simp [oldTagged,MixedOrdinary.cubic,Polynomial.eval_finsetSum,φ]
    have hform : f (MixedOrdinary.transverse θ u) = transverseForm φ θ (fun j => f (u j)) := by
      simp [MixedOrdinary.transverse,transverseForm,φ]
    simpa only [map_add,map_pow,htail,hrhs,hform,c] using heq

end HereditaryAtomicity.PrimeCounterexample.MixedPoints.TaggedRound
