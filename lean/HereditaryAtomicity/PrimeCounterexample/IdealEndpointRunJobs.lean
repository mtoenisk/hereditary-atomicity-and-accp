import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunAtomicity

/-! # Fair jobs on the same countable ambient field and arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open IdealEndpointSurvival
open scoped Classical

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (MixedAdaptiveTower.ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

/-- Restrict the actual scheduler's sequence of ambient jobs to the ring
in which each served element already occurs. -/
def jobInUnion (job : ℕ → Option U) (inside : ∀ i z, job i = some z → z ∈ V.unionRing) (i : ℕ) :
    Option V.unionRing :=
  match h : job i with
  | none => none
  | some z => some ⟨z,inside i z h⟩

theorem jobInUnion_eq (job : ℕ → Option U) (inside : ∀ i z, job i = some z → z ∈ V.unionRing)
    (i : ℕ) (z : V.unionRing) : V.jobInUnion job inside i = some z ↔ job i = some (z : U) := by
  unfold jobInUnion
  split
  next he => rw [he]; simp
  next w he =>
    constructor
    · intro h
      exact he.trans (congrArg some (congrArg (fun a : V.unionRing => (a : U)) (Option.some.inj h)))
    · intro h
      exact congrArg some (Subtype.ext (Option.some.inj (he.symm.trans h)))

/-- Primitive roots and membership for the scheduler in U are the same as
those for the isomorphic stage inside the arithmetic union. -/
theorem eligible_in_ambient (L : NonnegativeAdditiveLength V.unionRing) (threshold : ℝ) (i : ℕ) (z : V.unionRing)
    (h : RawEligible V.stage p L threshold i z) : ∃ a : V.ring i, (a : U) = z ∧ threshold ≤ L.degree z ∧
      ∀ v : FractionRing (V.ring i), v^p ≠ algebraMap _ _ a := by
  obtain ⟨a,ha,hs,hp⟩ := h
  let E := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (V.ring i))
    (L := FractionRing (V.stage i)) (V.stageEquiv i)
  refine ⟨(V.stageEquiv i).symm a,congrArg Subtype.val ha,hs,fun v hv => hp (E v) ?_⟩
  rw [← map_pow,hv]
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,(V.stageEquiv i).apply_symm_apply]

/-- Fairness of the online schedule on the ambient carrier supplies fairness
for the raw-stage repair criterion. -/
theorem fair_in_union (L : NonnegativeAdditiveLength V.unionRing) (threshold : ℝ) (job : ℕ → Option U)
    (eligible : ℕ → U → Prop) (inside : ∀ i z, job i = some z → z ∈ V.unionRing)
    (serve : ∀ i (a : V.ring i), threshold ≤ L.degree (V.intoUnion i a) →
      (∀ v : FractionRing (V.ring i), v^p ≠ algebraMap _ _ a) → eligible i (a : U))
    (fair : ∀ w, (∃ j, ∀ i ≥ j, eligible i w) → ∃ i, job i = some w) :
    ∀ z : V.unionRing, (∃ j, ∀ i ≥ j, RawEligible V.stage p L threshold i z) →
      ∃ i, V.jobInUnion job inside i = some z := by
  rintro z ⟨j,hj⟩
  have he (i : ℕ) (hi : j ≤ i) : eligible i (z : U) := by
    obtain ⟨a,ha,hs,hp⟩ := V.eligible_in_ambient L threshold i z (hj i hi)
    have hz : V.intoUnion i a = z := Subtype.ext ha
    exact ha ▸ serve i a (hz.symm ▸ hs) hp
  obtain ⟨i,hi⟩ := fair (z : U) ⟨j,he⟩
  exact ⟨i,(V.jobInUnion_eq job inside i z).mpr hi⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
