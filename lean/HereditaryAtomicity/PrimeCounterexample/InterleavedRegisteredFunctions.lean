import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryBudget
import HereditaryAtomicity.PrimeCounterexample.InterleavedProtectedRadical
import Mathlib.Data.Finset.Preimage

/-! # Finite registration of dividends across all interleaved raw orders -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

/-- Fix the numbering on the common ambient field before constructing the run. -/
def ambientNumbering (Ω : Type*) [Countable Ω] : Ω ↪ ℕ :=
  ⟨(Countable.exists_injective_nat Ω).choose,(Countable.exists_injective_nat Ω).choose_spec⟩

/-- At round i all stage elements numbered at most i are registered.
The same ambient element has the same number through every pure step or cover. -/
def registeredFunctions {Ω A : Type*} (code : Ω ↪ ℕ) (embed : A ↪ Ω) (i : ℕ) : Finset A :=
  (Finset.range (i+1)).preimage (code ∘ embed) (code.injective.comp embed.injective).injOn

theorem mem_registeredFunctions {Ω A : Type*} (code : Ω ↪ ℕ) (embed : A ↪ Ω) (i : ℕ) (a : A) :
    a ∈ registeredFunctions code embed i ↔ code (embed a) ≤ i := by
  simp only [registeredFunctions,Finset.mem_preimage,Finset.mem_range,Function.comp_apply,Nat.lt_succ_iff]

/-- One fixed bound gives both numerical registration and fibre protection
at every later round. The raw order at which the integral function first
occurs may be singular, and the later affine orders may vary. -/
theorem exists_dividend_registration {k Ω A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k[X] A] (code : Ω ↪ ℕ) (embed : A ↪ Ω) (f : A) (hf : f≠0) (hi : IsIntegral k[X] f) :
    ∃ (g : k[X]) (first : ℕ), g≠0 ∧ f ∣ algebraMap k[X] A g ∧
      ∀ i ≥ first, g.natDegree ≤ i ∧
        ∀ {B : Type*} (inc : B ↪ Ω) (f' : B), inc f'=embed f → f' ∈ registeredFunctions code inc i := by
  obtain ⟨g,hg,dvd⟩ := InterleavedBlockReturn.exists_seed_multiple f hf hi
  refine ⟨g,max (code (embed f)) g.natDegree,hg,dvd,?_⟩
  intro i h
  refine ⟨(le_max_right ..).trans h,?_⟩
  intro B inc f' eq
  rw [mem_registeredFunctions,eq]
  exact (le_max_left ..).trans h

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
