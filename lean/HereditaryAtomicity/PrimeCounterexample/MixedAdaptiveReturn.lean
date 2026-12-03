import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointReturn
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

/-! # Frobenius return in the actual adaptive arithmetic union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedRoundPreparation MixedProjection MixedPoints MixedEndpoints
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

def ordinaryRounds : OrdinaryRounds V.stage V.e V.y (V.seedIntoUnion ∘ u) V.θ V.N :=
  ⟨V.tagged,fun _ => rfl,V.e_next,V.tagged_rhs⟩

theorem seed_integral : V.seedIntoUnion.IsIntegral := by
  intro z
  obtain ⟨j,hj⟩ := V.stage_cover z
  let z' : (V.state j).A := ⟨(z : U),hj⟩
  change ((V.intoUnion j).comp (Subring.inclusion (V.state j).inc)).IsIntegralElem (V.intoUnion j z')
  exact ((V.state j).finiteA.to_isIntegral z').map (V.intoUnion j)

theorem intoUnion_integral (i : ℕ) : (V.intoUnion i).IsIntegral :=
  RingHom.IsIntegral.tower_top (Subring.inclusion (V.state i).inc) (V.intoUnion i) V.seed_integral

local instance : Algebra (FinalConstants p V.C) U :=
  ((algebraMap (ConstantClosure p) U).comp (FinalConstants p V.C).val.toRingHom).toAlgebra

def ambient : V.unionRing →ₐ[FinalConstants p V.C] U := ⟨V.unionRing.subtype,fun _ => rfl⟩

variable [CharP U p] [Algebra (ZMod p) U]

/-- Retain the degree bound that was imposed on the particular generator
family before this run chose its exponents. -/
def BoundedTags (i : ℕ) : Prop := ∀ (W : ValuationSubring U) (j : ℕ), j ∈ (V.round i).prep.T.slots →
  W.valuation ((V.round i).prep.T.a j : U) ≤ max (W.valuation ((V.state i).endpoint : U))
    (transverseMaximum W.valuation (fun l => (u l : U))) ^ (V.round i).prep.request.generatorBound

abbrev EndpointProjection {i : ℕ} (Z : State p S i) (u : Fin s → S) :=
  Algebra.IsIntegral (Algebra.adjoin (ZMod p) (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A

/-- Reverse finiteness at every selected stage follows inductively from
the initial projection and the actual tag and exponent choices. -/
theorem endpoint_projections [Algebra.FiniteType ℤ S]
    (start : EndpointProjection (V.state 0) u) (hb : ∀ i, V.BoundedTags i) :
    ∀ i, EndpointProjection (V.state i) u := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    let B := (V.round i).prep
    have hd : B.request.generatorBound < B.weights.N := by
      have := B.weights.generator
      have := B.weights.positive
      omega
    have hm : 4*B.request.generatorBound ≤ B.weights.m := by
      have := B.weights.m_large
      omega
    have h := (V.round i).chosen.finite_over_endpoint ih B.request.generatorBound hd hm (hb i)
    rw [V.next_eq i]
    let Z := (V.round i).chosen.next
    let P := V.post i
    let : Algebra (ZMod p) P.ring := MixedPrimeAlgebra.subring (D := U) P.ring
    let C := Algebra.adjoin (ZMod p)
      (insert P.enlarge.endpoint (Set.range (Subring.inclusion P.enlarge.inc ∘ u)))
    have hold : EndpointProjection Z u := @Algebra.IsIntegral.of_finite _ _ _ _ _ h
    apply integral_over_mapped_coordinates (k := ZMod p) (Subring.inclusion P.inc)
      P.finite.to_isIntegral _ hold C
    · intro c
      have eq : (Subring.inclusion P.inc).comp (algebraMap (ZMod p) Z.A) =
          algebraMap (ZMod p) P.ring := Subsingleton.elim _ _
      exact (RingHom.congr_fun eq c).symm ▸ C.algebraMap_mem c
    · intro z hz
      apply Algebra.subset_adjoin (R := ZMod p)
        (s := insert P.enlarge.endpoint (Set.range (Subring.inclusion P.enlarge.inc ∘ u)))
      rcases Set.mem_insert_iff.mp hz with h | ⟨j,h⟩
      · exact Set.mem_insert_iff.mpr (Or.inl (congrArg (Subring.inclusion P.inc) h))
      · exact Set.mem_insert_of_mem _ ⟨j,congrArg (Subring.inclusion P.inc) h⟩

omit [Algebra (ZMod p) U] in
/-- The finite-stage reverse projection reaches all of the raw arithmetic
union over the final constant field; no scalar extension of a finite old
stage is used in this step. -/
theorem union_endpoint_projection (i : ℕ) (h : EndpointProjection (V.state i) u) :
    Algebra.IsIntegral (Algebra.adjoin (FinalConstants p V.C)
      (insert (V.e i) (Set.range (V.seedIntoUnion ∘ u)))) V.unionRing := by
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

/-- The literal seed maps, chosen fields, equations, residue reservations,
and s+1 block projection imply return for every non-ACCP subring of this
union, once its actual small-divisor descent is supplied. -/
theorem elementwise_return [Algebra.FiniteType ℤ S]
    (start : EndpointProjection (V.state 0) u) (hb : ∀ i, V.BoundedTags i)
    (L : NonnegativeAdditiveLength V.unionRing) (hy : ∀ i, 0 < L.degree (V.y i))
    (hc : ∀ z : V.unionRing, z ≠ 0 → L.degree z = 0 → IsIntegral (ZMod p) z)
    (small : ∀ z : V.unionRing, z ≠ 0 → 0 < L.degree z → HasSmallBlockDivisors L (FinalConstants p V.C) V.y z)
    (B : Subring V.unionRing) (hB : ¬ WfDvdMonoid B) (z : V.unionRing) : ∃ n, z^(p^n) ∈ B := by
  let d (i : ℕ) := (V.round i).prep.request.generatorBound
  apply V.ordinaryRounds.elementwise_return_of_separates V.ambient Subtype.val_injective V.theta_injective
    (fun i => V.union_endpoint_projection i (V.endpoint_projections start hb i)) d _ _ _ _ _ _
    V.slope L hy hc small (fun b ho => V.separates b (fun _ _ hj => ho.disjoint hj)) B hB z
  · intro i
    have h := (V.round i).prep.weights.generator
    have h' := (V.round i).prep.weights.positive
    change d i < (V.round i).prep.weights.N
    dsimp only [d]
    omega
  · intro i
    change 4*(V.round i).prep.request.generatorBound ≤ (V.round i).prep.weights.m
    have := (V.round i).prep.weights.m_large
    omega
  · intro i
    change 2*(V.round i).prep.T.height < (V.round i).prep.weights.m
    have := (V.round i).prep.weights.m_large
    omega
  · intro i
    change (V.round i).prep.weights.N ≤ (V.round i).prep.weights.m
    have := (V.round i).prep.weights.shallow
    omega
  · exact fun i => (V.round i).prep.weights.n_large
  · exact fun W _ i j hj => hb i W j hj

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run
