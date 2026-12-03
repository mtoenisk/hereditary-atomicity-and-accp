import HereditaryAtomicity.PrimeCounterexample.MixedEndpointConclusion
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion
import HereditaryAtomicity.PrimeCounterexample.BirationalWitness

/-! # The conductor and bad pair of the mixed one-endpoint subring -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open scoped MixedPrimeAlgebra

/-- The Frobenius subring, its normalization, and its two distinguished
elements are all formed inside the specified one-endpoint domain. -/
def BirationalWitness.MixedProperties {D : Type} [CommRing D] [IsDomain D]
    (p r : ℕ) [Fact p.Prime] [CharP D p] (e : ℕ → D) : Prop :=
  let S := BirationalWitness.ring p e
  IsFractionRing S (FractionRing D) ∧ IsIntegralClosure D S (FractionRing D) ∧
    ringKrullDim S = r ∧ Algebra.trdeg (ZMod p) (FractionRing S) = r ∧ e 0 ∉ S ∧
    (∀ w : D, w ∈ BirationalWitness.endpointIdeal p e ↔ ∀ a : D, w*a ∈ S) ∧
    Factorization.IsHereditarilyAtomic S ∧ ¬ Factorization.IsStronglyAtomicDomain S ∧
    ¬ Factorization.IsWeakACCP S ∧ ¬ WfDvdMonoid S ∧
    ∃ x y : S, (x : D) = e 0 ^ p ∧ (y : D) = e 0 ^ (p+1) ∧ BadResidualPair x y

theorem MixedEndpoints.Conclusion.birational_properties {D : Type} [CommRing D] [IsDomain D]
    {p r : ℕ} [Fact p.Prime] [CharP D p] [IsIntegrallyClosed D]
    {e : ℕ → D} (h : MixedEndpoints.Conclusion p r D e) (y : ℕ → D)
    (split : ∀ i, e i = e (i+1) * y i) (hz : e 0 ≠ 0) (hrad : IsRadical (e 0)) :
    BirationalWitness.MixedProperties p r e := by
  have strict (i : ℕ) : (Ideal.span {e i} : Ideal D) < Ideal.span {e (i+1)} :=
    h.chain (Nat.lt_succ_self i)
  have nonunit (i : ℕ) : ¬ IsUnit (y i) := by
    intro hu
    apply (strict i).ne
    apply Ideal.span_singleton_eq_span_singleton.mpr
    rw [split i]
    exact (associated_mul_unit_right _ _ hu).symm
  have endpoint (i : ℕ) : ¬ IsUnit (e i) := by
    intro hu
    have lt := strict i
    rw [Ideal.span_singleton_eq_top.mpr hu] at lt
    exact (not_lt_of_ge le_top) lt
  have dvd (i : ℕ) : e (i+1) ∣ e i := ⟨y i,split i⟩
  obtain ⟨ha,hs,hw⟩ := BirationalWitness.factorization_properties p e h.hereditary y split
    nonunit hz hrad
  have bad : ¬ WfDvdMonoid (BirationalWitness.ring p e) :=
    fun accp => hw (Factorization.isWeakACCP_of_wfDvdMonoid accp)
  obtain ⟨hd,ht,_⟩ := h.subrings _ bad
  exact ⟨BirationalWitness.birational p e hz,BirationalWitness.normalization p e,hd,ht,
    BirationalWitness.seed_not_mem p e dvd hz hrad endpoint,
    BirationalWitness.mem_ideal_iff_mul_mem p e dvd hz hrad,ha,hs,hw,bad,
    BirationalWitness.seed_bad_pair p e y split nonunit hz hrad⟩

namespace MixedAdaptiveTower.Run

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}

/-- Radicality of the fixed seed at the finite stages passes to their directed union. -/
theorem seed_radical_of_stages (V : Run (p := p) (u := u) (a := a) (ha := ha))
    (rad : ∀ i, IsRadical (Subring.inclusion (V.increasing (Nat.zero_le i)) (V.state 0).endpoint)) :
    IsRadical (V.e 0) := by
  have member (i : ℕ) : V.e 0 ∈ V.stage i :=
    V.increasing (Nat.zero_le i) (V.state 0).endpoint.property
  refine BirationalWitness.isRadical_of_stages V.stage (V.e 0) ?_ member ?_
  · intro x b
    obtain ⟨i,hi⟩ := V.stage_cover x
    obtain ⟨j,hj⟩ := V.stage_cover b
    exact ⟨max i j,V.stage_mono (le_max_left i j) hi,V.stage_mono (le_max_right i j) hj⟩
  · intro i n x hx
    let f := V.stageEquiv i
    have hd := map_dvd f.symm hx
    rw [map_pow] at hd
    have hmap : f (Subring.inclusion (V.increasing (Nat.zero_le i)) (V.state 0).endpoint) =
        (⟨V.e 0,member i⟩ : V.stage i) := Subtype.ext (Subtype.ext rfl)
    simpa only [hmap,RingEquiv.apply_symm_apply] using map_dvd f (rad i n (f.symm x) hd)

end MixedAdaptiveTower.Run
end HereditaryAtomicity.PrimeCounterexample
