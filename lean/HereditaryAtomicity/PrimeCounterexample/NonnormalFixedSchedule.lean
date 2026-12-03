import HereditaryAtomicity.FieldCardinality
import HereditaryAtomicity.PrimeCounterexample.NonnormalInfiniteSchedule
import HereditaryAtomicity.PrimeCounterexample.NonnormalFixedAmbient
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalRegistration

/-! # The nonnormal schedule in one fixed geometric algebraic closure -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

attribute [local instance] ChronologicalRound.finite

variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p
local notation "κ₀" => AlgebraicClosure k
local notation "F" => RatFunc κ₀
local notation "K" => RatFunc k
local notation "Ω₀" => AlgebraicClosure F

private local instance : DecidableEq F := Classical.decEq _
private local instance : DecidableEq K := Classical.decEq _
attribute [local instance 2000] Algebra.toSMul
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle

attribute [local instance] arithmeticConstants geometricConstants arithmeticTriangle arithmeticRationalTriangle
  geometricRationalTriangle geometricTriangle seedGeometricTriangle

local instance fixedAmbientCountable : Countable Ω₀ := by
  let : Countable κ₀ := countable_of_algebraic (ZMod p) κ₀
  let : Countable κ₀[X] := CharTwoCounterexample.Schedule.countable_of_finiteType κ₀ κ₀[X]
  let : Countable F := (IsLocalization.mk'_surjective (S := F) (nonZeroDivisors κ₀[X])).countable
  exact countable_of_algebraic F Ω₀

/-- The complete schedule exists in the fixed countable closure, for every
choice of numerical ordinary and firing cutoffs. Its raw orders, local
weighted roots, protected ordinary models and selected prime-degree rows
are all part of the resulting infinite witness. -/
theorem exists_seeded_physical_schedule (ordinaryCut fireCut : ℕ → PhysicalStage p κ₀ Ω₀ → ℕ) :
    ∃ H : ∀ i,PositiveHistory (p := p) (C := κ₀) (Ω := Ω₀) i,
      (H 0).stage=physicalSeed p ∧
      (∀ i,∃ s : ChronologicalRound i (H i).stage (H (i+1)).stage (H i).history (H (i+1)).history,
        ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i) ∧
      ∃ A : ℕ →o Subalgebra k[X] Ω₀, (∀ i,A i=(H i).stage.order) ∧ (∀ i,Module.Finite k[X] (A i)) ∧
        (∀ i (a : A i), ∃ j,∃ b ∈ Subfield.closure (A j : Set Ω₀),b^p=a) := by
  apply exists_infinite_physical_run (physicalSeed p) _ ordinaryCut fireCut
  change 0<((physicalSeed p).boundary (Subfield.inclusion (physicalSeed p).fields.contains
    (algebraMap k[X] (physicalSeed p).fields.arithmetic X))).log
  rw [(physicalSeed_pole p).2]
  decide

/-- One numerical schedule registers all ambient dividends by a fixed enumeration and
requires every prime inserted after ordinary step i to exceed i. -/
theorem exists_registered_physical_schedule :
    ∃ H : ∀ i,PositiveHistory (p := p) (C := κ₀) (Ω := Ω₀) i,
      (H 0).stage=physicalSeed p ∧
      (∀ i,∃ s : ChronologicalRound i (H i).stage (H (i+1)).stage (H i).history (H (i+1)).history,
        registeredOrdinaryCut (ambientNumbering Ω₀) i s.before≤s.protectedChoice.round ∧ s.cutoff=(fun _ => i)) ∧
      ∃ A : ℕ →o Subalgebra k[X] Ω₀, (∀ i,A i=(H i).stage.order) ∧ (∀ i,Module.Finite k[X] (A i)) ∧
        (∀ i (a : A i), ∃ j,∃ b ∈ Subfield.closure (A j : Set Ω₀),b^p=a) :=
  exists_seeded_physical_schedule p (registeredOrdinaryCut (ambientNumbering Ω₀)) (fun i _ => i)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
