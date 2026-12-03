import HereditaryAtomicity.PrimeCounterexample.MixedRegularRepair
import HereditaryAtomicity.PrimeCounterexample.MixedEligibilityTransport
import HereditaryAtomicity.PrimeCounterexample.MixedFairIdle

/-! # Fair normalized one-endpoint tower in its fixed arithmetic overfield -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedInfinityNorm MixedDivisorDegree MixedPrincipalSize IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [IsAlgClosed U] [Countable U]
  [Algebra (ConstantClosure p) U] [CharP U p] [Algebra (ZMod p) U] {S : Subring U}
  [Algebra.FiniteType ℤ S] (F : FixedSeed p S s) (u : Fin s → S)
  {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω

theorem fairRegularRun
    (marks : ∀ i (Z : State p S i), F.WitnessWithConstants u Z → Finset (Z.A →+* Ω))
    (count : Count u a ha (fun _ Z => F.WitnessWithConstants u Z) (F.regularPolicy u a ha marks))
    (Z₀ : State p S 0) (v₀ : F.WitnessWithConstants u Z₀) :
    ∃ V : FairRun (F.regularPolicy u a ha marks) (fun _ Z => F.eligible Z)
        (fun _ _ r => servedModel F u a ha r), V.state 0 = Z₀ ∧
        ∀ i, V.job i = none → V.post i = Refinement.identity _ := by
  let pol := F.regularPolicy u a ha marks
  apply exists_fairRun_with_idle pol _ _ count Z₀ v₀
  intro i Z v r z hz
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing (MixedCommonImage.Stage Ω Z.A)) :=
    FixedSeed.fractionAlgebra S₀ (MixedCommonImage.Stage Ω Z.A)
  let := v.normal
  let := v.finite
  let := v.separable
  let q := above (IsDiscreteValuationRing.maximalIdeal (BoundaryBase (Fin (s+1)) Ω
    (K := FractionRing S₀))) v.boundary.choose
  have hgood : certifiesOpen F u v.toGeometry r.round.prep r.round.H := by
    rw [r.open_eq]
    exact r.ready.choose_spec.2
  obtain ⟨had,_,hn⟩ := hgood
  obtain ⟨_,_,sep⟩ := r.round.chosen.arithmetic_successor q v.tensor had
    (hn r.round.chosen.geometricCubic r.round.chosen.onOpen)
  have qualifies := eligible_of_inclusion F u v.toGeometry r.successor.toGeometry
    r.round.chosen.inc sep z hz
  obtain ⟨P,served,good⟩ := repairEligible F u r.successor z qualifies
  exact ⟨P,⟨served.1,r.successor,served⟩,good⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
