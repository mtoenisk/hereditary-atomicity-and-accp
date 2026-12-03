import HereditaryAtomicity.PrimeCounterexample.MixedFairSplits
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointConclusion

/-! # Factorization and subring dimensions in the selected fair arithmetic run -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedEndpoints MixedPoints CharTwoCounterexample
open scoped WithZero MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [CharP U p]
  [Algebra (ZMod p) U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable {Q : (i : ℕ) → State p S i → Type*} {G : Policy u a ha Q}
  {eligible : ∀ i, State p S i → U → Prop}

private theorem finiteType_over_prime (B : Type*) [CommRing B] [Algebra (ZMod p) B]
    [Algebra.FiniteType ℤ B] : Algebra.FiniteType (ZMod p) B := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [Subsingleton.elim ((algebraMap (ZMod p) B).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ B)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

omit [Algebra (ZMod p) U] [CharP U p] in
theorem Run.stage_radical (V : Run (p := p) (u := u) (a := a) (ha := ha)) (i : ℕ)
    (hrad : IsRadical (V.state i).endpoint) : IsRadical (V.markedEndpointAt i) := by
  have transfer {A B : Type} [CommRing A] [CommRing B] (f : A ≃+* B)
      (b : A) (hb : IsRadical b) : IsRadical (f b) := by
    intro n x hx
    have h : b ∣ (f.symm x)^n := by
      simpa only [map_pow, RingEquiv.symm_apply_apply] using (map_dvd f.symm hx)
    simpa only [RingEquiv.apply_symm_apply] using map_dvd f (hb n _ h)
  exact transfer (V.stageEquiv i) _ hrad

/-- Every factorization property, the explicit strict chain, and the
subring invariants concern the domain produced by this specific fair run.
The seed identification, selected ordinary models, dyadic ratio sizes and
geometric divisor descent are local construction inputs. -/
theorem FairRun.conclusion [Algebra.FiniteType ℤ S]
    (T : FairRun G eligible (fun _ _ R => RefinedChildren R))
    (source : MvPolynomial (Fin (s+1)) (ZMod p) ≃+* S)
    (start : Run.EndpointProjection (T.state 0) u)
    (hb : ∀ i, T.BoundedTags i) (normal : ∀ i, IsIntegrallyClosed (T.ring i))
    (radical : ∀ i, IsRadical (T.state i).endpoint) (fibres : T.OrdinaryFibres)
    (L : NonnegativeAdditiveLength T.unionRing) (hseed : L.degree (T.e 0) = 8)
    (ratio : ∀ i, L.degree (T.y i) = L.degree (T.e i) * ((T.round i).prep.weights.m : ℝ) /
      ((T.round i).prep.weights.m+(T.round i).prep.weights.n : ℕ))
    (qualifies : ∀ i (z : T.ring i), 5 ≤ L.degree (T.intoUnion i z) →
      (∀ b : FractionRing (T.ring i), b^p ≠ algebraMap _ _ z) → eligible i (T.state i) z)
    (sep : ∀ i, letI := (T.fractionStep i).toAlgebra
      Algebra.IsSeparable (FractionRing (T.ring i)) (FractionRing (T.ring (i+1))))
    (hc : ∀ z : T.unionRing, z ≠ 0 → L.degree z = 0 → IsIntegral (ZMod p) z)
    (small : ∀ z : T.unionRing, z ≠ 0 → 0 < L.degree z →
      HasSmallBlockDivisors L (FinalConstants p T.C) T.y z)
    (v : (i : ℕ) → Valuation (FractionRing (T.stage i)) ℤᵐ⁰)
    (hpole : ∀ i (z : T.stage i), ¬ IsIntegral (ZMod p) (z : T.unionRing) →
      0 < ((v i) (algebraMap (T.stage i) _ z)).log) :
    Conclusion p (s+1) T.unionRing T.e := by
  let V := T.toRun
  let stageNormal (i : ℕ) : IsIntegrallyClosed (V.stage i) := by
    let := normal i
    exact IsIntegrallyClosed.of_equiv (V.stageEquiv i)
  let stageFintype (i : ℕ) : Algebra.FiniteType (ZMod p) (V.stage i) := by
    let : Algebra.FiniteType ℤ (V.ring i) :=
      MixedRoundPreparation.finiteType_of_inclusion (V.state i).inc (V.state i).finiteA
    let : Algebra.FiniteType ℤ (V.stage i) := Algebra.FiniteType.of_surjective
      (V.stageEquiv i).toIntAlgEquiv.toAlgHom (V.stageEquiv i).surjective
    exact finiteType_over_prime _
  have hi (i : ℕ) : (V.stage i).subtype.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (V.stageEquiv i).toRingHom
    exact V.intoUnion_integral i
  have budget := V.endpoint_bounds L hseed ratio
  have pos (i : ℕ) : 0 < L.degree (V.y i) := (budget i).2.1
  have point (i : ℕ) : ∃ P : (V.round i).chosen.A →+* ConstantClosure p, P (V.round i).chosen.x = 0 := by
    let : Algebra.FiniteType ℤ (V.round i).chosen.A :=
      MixedRoundPreparation.finiteType_of_inclusion ((V.state i).inc.trans (V.round i).chosen.inc)
        ((V.round i).chosen.finiteA.comp (V.state i).finiteA)
    let : Algebra.FiniteType (ZMod p) (V.round i).chosen.A := finiteType_over_prime _
    apply V.endpoint_point_of_nonunit
    intro h
    have hzero : L.degree (V.x i) = 0 := L.map_unit _ (h.map (V.fromNext i))
    rw [V.e_next] at hzero
    linarith [(budget (i+1)).1.1]
  have he (i : ℕ) : (V.markedEndpointAt i : V.unionRing) ≠ 0 :=
    fun h => (V.state i).nonzero (congrArg Subtype.val h)
  have ret := V.elementwise_return start hb L pos hc small
  obtain ⟨hHA,hw,hStrong,chain,hn⟩ := factorization_of_endpoint_splits V.stage_mono V.stage_cover hi
    (V.lifts_of_ordinary_fibres fibres) (fun i => V.stage_radical i (radical i)) he V.split L pos hc small v hpole
    (fun i z hprim hd => T.split_endpoint_multiple L qualifies sep (fun j => by linarith [(budget j).1.1])
      point i z hprim hd) ret
  let seed := V.seedIntoUnion.comp source.toRingHom
  have hin : Function.Injective seed := by
    intro x y h
    exact source.injective (Subtype.ext (congrArg (fun v : V.unionRing => (v : U)) h))
  have hint : seed.IsIntegral := RingHom.IsIntegral.trans _ _
    (source.toRingHom.isIntegral_of_surjective source.surjective) V.seed_integral
  obtain ⟨hdim,htr⟩ := dimensions_of_mvPolynomial_seed (p := p) (s+1) seed hin hint
  refine ⟨hHA,hw,hStrong,chain,hn,hdim,htr,ret,fun B hB => ?_⟩
  obtain ⟨hd,ht⟩ := dimensions_nonACCP_subring_of_mvPolynomial_seed (s+1) seed hin hint ret B hB
  exact ⟨hd,ht,isIntegral_of_elementwise_return B (ret B hB),
    isPurelyInseparable_fractionRing_of_elementwise_return B (ret B hB),
    isHomeomorph_comap_of_elementwise_return B (ret B hB)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
