import HereditaryAtomicity.PrimeCounterexample.NonnormalRunChainStalk
import HereditaryAtomicity.PrimeCounterexample.NonnormalRunProducts
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturn

/-! # Marked local rings of an arbitrary strict-chain subring of the actual union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial CharTwoCounterexample StageUnion Factorization
open scoped Polynomial
attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {S : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (S i) i)
    (steps : ∀ i,ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A
local notation "e" => unionEndpoint H steps
local notation "y" => unionRatio H steps
local notation "L" => interleavedUnionLength A (completeOrders_integral S H steps)

theorem marked_stalk_on_run (initial : (S 0).ArithmeticBoundary)
    (T : Subring Ω) (sub : T≤(D).toSubring) (f : T) (chain : HasStrictPrincipalIdealChainAt f)
    (small : HasSmallBlockDivisors L (ZMod p) y (⟨f,sub f.property⟩ : D))
    (returned : ∀ a : D, ∃ d : ℕ,(a:Ω)^(p^d)∈T)
    (N n : ℕ) (hn : (e N:Ω)^n∈T) (M : MaximalSpectrum T) (hm : (⟨(e N:Ω)^n,hn⟩:T)∈M.asIdeal) :
    (D).toSubring≤(LocalSubring.ofPrime T M.asIdeal).toSubring := by
  let D' := (D).restrictScalars (ZMod p)
  let : CharP D' p := D'.val.toRingHom.charP Subtype.val_injective p
  have inside (i : ℕ) : (S i).order.toSubring≤D'.toSubring := le_iSup A i
  let G := chainRound H steps D' inside (e 0) (union_seed H steps) y
    (fun _ => rfl) (union_integral H steps)
  apply unionStalk_of_strict_chain D' e y (unionEndpoint_ne_zero H steps 0) (union_product H steps) (union_integral H steps) G
    _ (ratio_and_endpoint_distinct H steps) L (fun i => (ratio_nonzero_positive H steps initial i).2)
    (integral_of_zero_size H steps initial) T sub f chain small returned N n hn M hm
  intro a
  obtain ⟨j,hj⟩ := (mem_ring A).mp a.property
  refine ⟨j,fun i hi => ⟨?_,union_integral H steps a⟩⟩
  change (a:Ω)∈(G i).old
  rw [show (G i).old=(S i).fields.arithmetic.restrictScalars (ZMod p) from
    chainRound_old H steps D' inside (e 0) (union_seed H steps) y (fun _ => rfl) (union_integral H steps) i]
  obtain ⟨b,_,hb⟩ := (A).monotone hi hj
  exact hb ▸ b.property

/-- The registered ordinary bound alone supplies both the chain-divisor
estimate and the Frobenius return required for stalk recovery. -/
theorem marked_stalk_of_registered_scalar (initial : (S 0).ArithmeticBoundary)
    (signed : ∀ a : D, a≠0 → ∃ c, ∀ j ≥ c, ∀ b : (S j).order, (b:Ω)=(a:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize (ZMod p))
        (Subalgebra.inclusion (steps j).pure.inclusion b) (steps j).ordinaryRatio)
    (T : Subring Ω) (sub : T≤(D).toSubring) (f : T) (chain : HasStrictPrincipalIdealChainAt f)
    (N n : ℕ) (hn : (e N:Ω)^n∈T) (M : MaximalSpectrum T) (hm : (⟨(e N:Ω)^n,hn⟩:T)∈M.asIdeal) :
    (D).toSubring≤(LocalSubring.ofPrime T M.asIdeal).toSubring := by
  let a : D := ⟨f,sub f.property⟩
  have nz : a≠0 := fun h => chain.ne_zero (Subtype.ext (congrArg (fun z : D => (z:Ω)) h))
  have bad : ¬WfDvdMonoid T := by
    obtain ⟨g,_,_,mono⟩ := chain
    exact not_wfDvdMonoid_iff_exists_strictMono_principalIdealChain.mpr
      ⟨fun i => Ideal.span {g i},fun i => ⟨g i,rfl⟩,mono⟩
  exact marked_stalk_on_run H steps initial T sub f chain
    (small_blocks_of_registered_scalar H steps initial a nz (signed a nz))
    (returns_in_strict_subring H steps initial signed T sub bad) N n hn M hm

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun
