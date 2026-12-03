import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenTags
import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRequests
import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteCarriers

/-! # The two literal geometric rings in each alternating round -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower MixedDivisorDegree
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U}
    {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible) (F : FixedSeed p S s)
local notation "Ω" => ConstantClosure p
local notation "R₀" => Seed (Fin (s+1)) Ω
local notation "Carrier" => @Subalgebra R₀ U _ _ F.ambientSeed

/-- The preparation preserves both endpoint values. It can be the identity,
or a genuine balanced cover chosen for this particular old stage. -/
def absoluteHalf (j : ℕ) : Carrier := if j%2=0 then F.fixedCarrier (V.stage (j/2)).toBase
  else F.fixedCarrier (V.beforeOrdinary (j/2))

@[simp] theorem absoluteHalf_even (i : ℕ) :
    V.absoluteHalf F (2*i) = F.fixedCarrier (V.stage i).toBase := by
  rw [absoluteHalf,ite_eq_left (by omega)]
  exact congrArg (fun n => F.fixedCarrier (V.stage n).toBase) (show 2*i/2=i by omega)

@[simp] theorem absoluteHalf_odd (i : ℕ) :
    V.absoluteHalf F (2*i+1) = F.fixedCarrier (V.beforeOrdinary i) := by
  rw [absoluteHalf,ite_eq_right (by omega)]
  exact congrArg (fun n => F.fixedCarrier (V.beforeOrdinary n)) (show (2*i+1)/2=i by omega)

theorem chosen_carrier (i : ℕ) :
    F.fixedCarrier (V.stage (i+1)).toBase = F.fixedCarrier (V.choice i).chosen.next := by
  rw [V.next_eq]
  rfl

def absoluteHalves : let := F.ambientSeed; ℕ →o Carrier := by
  let := F.ambientSeed
  refine ⟨V.absoluteHalf F, monotone_nat_of_le_succ fun j => ?_⟩
  obtain ⟨i,rfl|rfl⟩ := j.even_or_odd'
  · rw [V.absoluteHalf_even,V.absoluteHalf_odd]
    exact Algebra.adjoin_mono (R := Ω) (V.choice i).before.le
  · rw [V.absoluteHalf_odd,show 2*i+1+1=2*(i+1) by omega,V.absoluteHalf_even,V.chosen_carrier]
    exact Algebra.adjoin_mono (R := Ω) (V.choice i).chosen.inc

local notation "G" => V.absoluteHalves F

theorem absolute_contains (i : ℕ) : let := F.ambientSeed; (V.stage i).A ≤ (G (2*i)).toSubring := by
  let := F.ambientSeed
  change _ ≤ (V.absoluteHalf F (2*i)).toSubring
  rw [V.absoluteHalf_even]
  exact fun _ h => Algebra.subset_adjoin h

/-- An odd transition is precisely the selected cubic. The dummy coordinate
on a balanced transition does not enter the divisor estimate. -/
def absoluteRatio (j : ℕ) : let := F.ambientSeed; G (j+1) := by
  let := F.ambientSeed
  refine ⟨if j%2=1 then ((V.choice (j/2)).chosen.y : U) else 1,?_⟩
  by_cases h : j%2=1
  · rw [ite_eq_left h]
    change _ ∈ V.absoluteHalf F (j+1)
    rw [show j+1=2*(j/2+1) by omega,V.absoluteHalf_even,V.chosen_carrier]
    exact (show ((V.choice (j/2)).chosen.y : U) ∈
      Algebra.adjoin Ω ((V.choice (j/2)).chosen.A : Set U) from
      Algebra.subset_adjoin (V.choice (j/2)).chosen.y.property)
  · rw [ite_eq_right h]
    exact (G (j+1)).one_mem

theorem absoluteRatio_odd (i : ℕ) : let := F.ambientSeed; (V.absoluteRatio F (2*i+1) : U) = V.run.y i := by
  let := F.ambientSeed
  change (if (2*i+1)%2=1 then ((V.choice ((2*i+1)/2)).chosen.y : U) else 1) = _
  rw [ite_eq_left (by omega)]
  exact (congrArg (fun n => ((V.choice n).chosen.y : U)) (show (2*i+1)/2=i by omega)).trans (V.chosen_y i)

variable [CharP U p]

/-- The fixed-seed normality, freeness and unique boundary hold before and
after each balanced preparation, on the actual carriers of the selected run. -/
theorem absoluteFacts
    (before : ∀ i, Nonempty (F.Witness (V.stage i).toBase u))
    (prepared : ∀ i, Nonempty (F.Witness (V.beforeOrdinary i) u))
    (j : ℕ) : let := F.ambientSeed; FixedSeed.AbsoluteFacts (p := p) (s := s) (G j) := by
  let := F.ambientSeed
  change FixedSeed.AbsoluteFacts (p := p) (s := s) (V.absoluteHalf F j)
  obtain ⟨i,rfl|rfl⟩ := j.even_or_odd'
  · rw [V.absoluteHalf_even]
    exact F.facts_of_carrier rfl _ (before i).some _ rfl
  · rw [V.absoluteHalf_odd]
    exact F.facts_of_carrier rfl _ (prepared i).some _ rfl

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History
