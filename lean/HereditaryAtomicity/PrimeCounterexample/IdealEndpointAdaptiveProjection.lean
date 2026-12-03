import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStageBound
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptivePoints
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBlockReturn
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNextProjection
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn

/-! # Frobenius return on the actual arithmetic marked run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Module Polynomial MixedRoundPreparation MixedAdaptiveTower MixedProjection
open IdealEndpointProjection MixedPoints TwoEndpointProjection CharTwoCounterexample
open scoped MixedPrimeAlgebra Polynomial

variable {p s ℓ i : ℕ} [Fact p.Prime] {U : Type*} [Field U] [CharP U p] [Algebra (ZMod p) U]
  [Algebra (ConstantClosure p) U] {S : Subring U} {u : Fin s → S}
variable {Z : Stage p S ℓ i} {B : Prepared Z.base u} {q : ℕ} {H : MvPolynomial (Fin 4) (ConstantClosure p)}

variable [IsAlgClosed U]

namespace Run
variable {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

private local instance : Algebra (FinalConstants p V.C) U :=
  ((algebraMap (ConstantClosure p) U).comp (FinalConstants p V.C).val.toRingHom).toAlgebra

def ambient : V.unionRing →ₐ[FinalConstants p V.C] U := ⟨V.unionRing.subtype,fun _ => rfl⟩

theorem endpoint_projections [Algebra.FiniteType ℤ S]
    (start : MixedAdaptiveTower.Run.EndpointProjection (V.state 0).base u)
    (hb : ∀ i, TagBound (V.state i) (V.round i).B) :
    ∀ i, MixedAdaptiveTower.Run.EndpointProjection (V.state i).base u := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    have h := (V.round i).selected.finite_projection hℓ ih (hb i)
    rw [V.next_eq i]
    let Z := (V.round i).selected.next
    let P := V.post i
    let : Algebra (ZMod p) P.ring := MixedPrimeAlgebra.subring (D := U) P.ring
    let C := Algebra.adjoin (ZMod p) (insert P.enlarge.endpoint (Set.range (Subring.inclusion P.enlarge.inc ∘ u)))
    have hold : MixedAdaptiveTower.Run.EndpointProjection Z.base u := @Algebra.IsIntegral.of_finite _ _ _ _ _ h
    apply integral_over_mapped_coordinates (k := ZMod p) (Subring.inclusion P.inc)
      P.finite.to_isIntegral _ hold C
    · intro c
      have eq : (Subring.inclusion P.inc).comp (algebraMap (ZMod p) Z.base.A) = algebraMap (ZMod p) P.ring := Subsingleton.elim _ _
      exact (RingHom.congr_fun eq c).symm ▸ C.algebraMap_mem c
    · intro z hz
      apply Algebra.subset_adjoin (R := ZMod p) (s := insert P.enlarge.endpoint (Set.range (Subring.inclusion P.enlarge.inc ∘ u)))
      rcases Set.mem_insert_iff.mp hz with h | ⟨j,h⟩
      · exact Set.mem_insert_iff.mpr (Or.inl (congrArg (Subring.inclusion P.inc) h))
      · exact Set.mem_insert_of_mem _ ⟨j,congrArg (Subring.inclusion P.inc) h⟩

omit [Algebra (ZMod p) U] [IsAlgClosed U] in
theorem union_projection (i : ℕ) (h : MixedAdaptiveTower.Run.EndpointProjection (V.state i).base u) :
    Algebra.IsIntegral (Algebra.adjoin (FinalConstants p V.C) (insert (V.e i) (Set.range (V.seedIntoUnion ∘ u)))) V.unionRing := by
  let k := FinalConstants p V.C
  let G := insert (V.e i) (Set.range (V.seedIntoUnion ∘ u))
  apply integral_over_mapped_coordinates (k := ZMod p) (V.intoUnion i) (V.intoUnion_integral i)
    _ h (Algebra.adjoin k G)
  · intro c
    have eq : (V.intoUnion i).comp (algebraMap (ZMod p) (V.ring i)) =
        (algebraMap k V.unionRing).comp (algebraMap (ZMod p) k) := Subsingleton.elim _ _
    exact (RingHom.congr_fun eq c).symm ▸ (Algebra.adjoin k G).algebraMap_mem (algebraMap (ZMod p) k c)
  · rintro z (rfl | ⟨j,rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))

/-- The actual marked run sends an elementwise Frobenius power back to
every non-ACCP subring, from its small-divisor theorem and finite choices. -/
theorem elementwise_return [Algebra.FiniteType ℤ S]
    {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hl : ∀ i, (V.round i).B.J = baseLabels a ha (V.state i).base (V.round i).B.request)
    (start : MixedAdaptiveTower.Run.EndpointProjection (V.state 0).base u)
    (hb : ∀ i, TagBound (V.state i) (V.round i).B)
    (L : NonnegativeAdditiveLength V.unionRing) (hy : ∀ i, 0 < L.degree (V.ratio i))
    (hc : ∀ z : V.unionRing, z ≠ 0 → L.degree z = 0 → IsIntegral (ZMod p) z)
    (small : ∀ z : V.unionRing, z ≠ 0 → 0 < L.degree z → HasSmallBlockDivisors L (FinalConstants p V.C) V.ratio z)
    (B : Subring V.unionRing) (hB : ¬ WfDvdMonoid B) (z : V.unionRing) : ∃ n, z^(p^n) ∈ B := by
  apply elementwise_return_of_ordered_blocks p L V.ratio hc hy small _ _ B hB z
  · intro r b ord
    apply Exists.intro (s+1)
    apply integral_marked_block_prefix p V.ambient Subtype.val_injective hℓ (V.seedIntoUnion ∘ u) V.θ V.theta_injective
      V.e V.ratio V.N (fun i => (V.round i).B.weights.m) V.ratio_ne_zero V.split
      (fun i => V.union_projection i (V.endpoint_projections start hb i)) _ V.slope b ord
    intro W _ i
    change MarkedStep W.valuation ((V.e (i+1) : V.unionRing) : U) _ _ _ _ _ _
    rw [← V.e_next i]
    exact (V.round i).selected.valueStep hℓ (hb i) W
  · intro r b ord f g h
    exact V.separates a ha hl b (fun _ _ hij => ord.disjoint hij) f g h

end Run
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
