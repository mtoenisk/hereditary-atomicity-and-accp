import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRepair
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointBalancedPreparation

/-! # A one-endpoint balanced refinement in the arithmetic run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
open TwoEndpointTower
attribute [local instance] FractionRing.liftAlgebra
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U}

/-- Any successful finite balanced preparation gives the needed finite
refinement of the ordinary arithmetic state. -/
def refinementOfPreparation {i : ℕ} {Z : State p S i} (P : Stage U)
    (h : Z.A ≤ P.ring) (finite : (Subring.inclusion h).Finite) : Refinement Z :=
  ⟨P.ring,h,finite⟩

section Balanced

open MixedDivisorDegree MixedPrincipalSize

variable {U₀ ι k : Type} [Field U₀] [IsAlgClosed U₀] [Algebra (ConstantClosure p) U₀]
variable [Field k] [Finite ι] [Nonempty ι] [CharP k p] [PerfectRing k p]
variable {S₀ : Subring U₀} {i : ℕ} (Z : State p S₀ i)

abbrev markedEndpoint : Stage U₀ := ⟨Z.A,fun _ => Z.endpoint,1⟩

/-- Serve a primitive request on a certified arithmetic stage using an actual
large-prime balanced cover embedded in its own common overfield. The finite
refinement is the range of that cover, and both children have the designated
geometric fibres. -/
theorem exists_balanced_refinement [IsIntegrallyClosed Z.A] [Algebra (Seed ι k) Z.A]
    [Module.Finite (Seed ι k) Z.A] [FaithfulSMul (Seed ι k) Z.A]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing Z.A)]
    (q : BoundaryFibre (ι := ι) (k := k) Z.A)
    (hq : ∀ q' : BoundaryFibre (ι := ι) (k := k) Z.A, q'=q)
    (z : U₀) (hz : Eligible p (markedEndpoint Z) (size (ι := ι) (k := k) Z.A) z) :
    ∃ P : Refinement Z, Children (ConstantClosure p) p
      (markedEndpoint Z) (markedEndpoint P.enlarge) P.inc z := by
  obtain ⟨w,_,N,hN⟩ := eventually_balanced_preparation (ConstantClosure p) (markedEndpoint Z) p q hq z hz
  obtain ⟨L,hL,hprime⟩ := Nat.exists_infinite_primes N
  obtain ⟨_,_,B,_,_,_,step,finite,children⟩ := hN L hL hprime
  exact ⟨refinementOfPreparation B step.le finite,children⟩

end Balanced

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
