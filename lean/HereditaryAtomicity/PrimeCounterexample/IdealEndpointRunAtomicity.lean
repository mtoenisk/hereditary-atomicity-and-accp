import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunFibres
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveProjection

/-! # Hereditary atomicity on the actual marked arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedAdaptiveTower IdealEndpointSurvival TwoEndpointTower CharTwoCounterexample MixedPoints
open scoped WithZero

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

theorem stage_integral (i : ℕ) : (V.stage i).subtype.IsIntegral :=
  RingHom.IsIntegral.tower_top (V.stageEquiv i).toRingHom (V.stage i).subtype (V.intoUnion_integral i)

/-- All geometric points used for survival are arithmetic-stage points. The
possibly infinite final field of constants enters through small divisor blocks.
Each served job is a balanced refinement of its actual selected ordinary stage. -/
theorem hereditary_of_refined_children [CharP V.unionRing p] [Algebra (ZMod p) V.unionRing]
    [∀ i, Algebra (ZMod p) (V.stage i)] [∀ i, Algebra.FiniteType (ZMod p) (V.stage i)]
    [∀ i, IsIntegrallyClosed (V.stage i)]
    (L : NonnegativeAdditiveLength V.unionRing)
    (positive : ∀ i, 0 < L.degree (V.ratio i))
    (small : ∀ w : V.unionRing, w ≠ 0 → 0 < L.degree w →
      HasSmallBlockDivisors L (FinalConstants p V.C) V.ratio w)
    (fibres : V.OrdinaryFibres)
    (active : ∀ i, ∃ P : (V.round i).selected.A →+* ConstantClosure p,
      P (V.round i).selected.H' = 0)
    (pole : (i : ℕ) → Valuation (FractionRing (V.stage i)) ℤᵐ⁰)
    (stagePole : ∀ i (a : V.stage i), ¬ IsIntegral (ZMod p) (a : V.unionRing) →
      0 < (pole i (algebraMap _ _ a)).log)
    (radical : ∀ i, (V.markedIdealAt i).IsRadical) (threshold : ℝ)
    (floor : ∀ i (a : V.stage i), a ≠ 0 → a ∈ V.markedIdealAt i → threshold ≤ L.degree (a : V.unionRing))
    (incl : ∀ i, FractionRing (V.stage i) →+* FractionRing (V.stage (i+1)))
    (comm : ∀ i (a : V.stage i), incl i (algebraMap _ _ a) =
      algebraMap _ _ (Subring.inclusion (V.stage_mono (Nat.le_succ i)) a))
    (sep : ∀ i, letI := (incl i).toAlgebra
      Algebra.IsSeparable (FractionRing (V.stage i)) (FractionRing (V.stage (i+1))))
    (job : ℕ → Option V.unionRing)
    (fair : ∀ w, (∃ j, ∀ i ≥ j, RawEligible V.stage p L threshold i w) → ∃ i, job i = some w)
    (child : ∀ i w, job i = some w → Children (ConstantClosure p) p
      (⟨(V.round i).selected.A,fun _ => (V.round i).selected.H',1⟩)
      (⟨(V.post i).ring,fun _ => (V.post i).enlarge.endpoint,1⟩) (V.post i).inc (w : U))
    (constant : ∀ x : V.unionRing, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (ret : ∀ T : Subring V.unionRing, ¬ WfDvdMonoid T → ∀ z : V.unionRing, ∃ n,z^(p^n) ∈ T) :
    Factorization.IsHereditarilyAtomic V.unionRing := by
  let lift := V.lifts_of_ordinary_fibres fibres
  have van (i : ℕ) (P : V.stage i →+* ConstantClosure p) :=
    kills_iff_generator_zero _ hℓ (V.markedIdealAt_pow i) P
  apply hereditary_of_fair_marked_stages (F := ConstantClosure p) (k₀ := ZMod p)
    V.stage V.stage_mono V.markedIdealAt p L V.ratio positive small
    (fun i => V.y_prior i (i+1) (Nat.lt_succ_self _)) V.stage_integral
    _ _ pole _ radical threshold floor incl comm sep job fair _ constant ret
  · intro i P hP
    obtain ⟨Q,hQ,h⟩ := lift.endpoint i P ((van i P).mp hP)
    exact ⟨Q,hQ,(van _ Q).mpr h⟩
  · intro i P hP
    exact lift.ratio i P ((van i P).mp hP)
  · intro z hz
    obtain ⟨i,hi⟩ := V.stage_cover z
    exact ⟨i,⟨z,hi⟩,rfl,stagePole i ⟨z,hi⟩ hz⟩
  · intro i w hw
    obtain ⟨P,hP⟩ := active i
    obtain ⟨b,c,m,n,hm,hs,hd,hr,hb,hc⟩ := V.split_of_refined_children (child i w hw) P hP
    exact ⟨b,c,m,n,hm,hs,hd,hr,(V.survives_iff b).mpr hb,(V.survives_iff c).mpr hc⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
