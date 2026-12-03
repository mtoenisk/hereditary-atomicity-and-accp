import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedSize
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedRadical
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSuccessor

/-! # The balanced marked repair at one common auxiliary prime

The same finite étale algebra realizes the normal successor, retains radical
extensions, and preserves every marked-ideal floor in the intrinsic norm size.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open CharTwoCounterexample MixedBalanced MixedPrincipalSize MixedDivisorDegree
open scoped nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type} [Field k] [Finite ι] [Nonempty ι]
variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

theorem eventually_marked_normalStep (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ t, t=Q)
    (f : A) (hf : ∀ b : FractionRing A, b^p ≠ algebraMap _ _ f)
    (hsize : 3 ≤ size (ι := ι) (k := k) A f) :
    ∃ N : ℕ, ∀ L ≥ N, L.Prime →
      let n := smallExponent p L
      let T := FactorCover.Ring f (p*L-n) n
      NormalStep (ι := ι) (k := k) A f p L ∧
        ∃ (_ : IsDomain T) (_ : IsIntegrallyClosed T) (_ : Module.Finite (Seed ι k) T)
          (_ : FaithfulSMul (Seed ι k) T),
        (∀ J : Ideal A, J.IsRadical → (J.map (algebraMap A T)).IsRadical) ∧
        ∀ (J : Ideal A) (μ : ℝ), (∀ a ∈ J, a ≠ 0 → μ ≤ size (ι := ι) (k := k) A a) →
          ∀ z ∈ J.map (algebraMap A T), z ≠ 0 → μ ≤ size (ι := ι) (k := k) T z := by
  have hfA (b : A) : b^p ≠ f := fun he => hf (algebraMap A _ b) ((map_pow _ b p).symm.trans (congrArg _ he))
  obtain ⟨N,hN⟩ := eventually_normalStep A p Q hq f hfA hsize
  obtain ⟨M,hM⟩ := eventually_preserves_size_floor A p Q hq f hf (by linarith)
  refine ⟨max N M,fun L hL hpL => ?_⟩
  let n := smallExponent p L
  let T := FactorCover.Ring f (p*L-n) n
  have H := hN L (by omega) hpL
  obtain ⟨dom,normal,free,fin,etale,faith,tower,finite,faithful,sep,_,unique,_⟩ := H
  let : IsDomain T := dom
  let : IsIntegrallyClosed T := normal
  let : Module.Free A T := free
  let : Module.Finite A T := fin
  let : Algebra.Etale A T := etale
  let : FaithfulSMul A T := faith
  let : IsScalarTower (Seed ι k) A T := tower
  let : Module.Finite (Seed ι k) T := finite
  let : FaithfulSMul (Seed ι k) T := faithful
  let : Algebra.IsSeparable (FractionRing A) (FractionRing T) := sep
  exact ⟨hN L (by omega) hpL,dom,normal,finite,faithful,
    IdealEndpointUnion.map_isRadical_of_finite_projective_etale,
    hM L (by omega) hpL T unique (AlgEquiv.refl : T ≃ₐ[A] T)⟩

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
