import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLocalNorm
import HereditaryAtomicity.PrimeCounterexample.MixedWeightedExcess

/-! # Weighted marked norm bounds on a finite normal affine stage

The local tests at each height-one prime of the old marked divisor are
applied in the corresponding semilocal normalization. Its norm order is
the global norm order at that prime. Summing over the marked support gives
the scalar contraction used in the ideal-endpoint one-step descent.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection Polynomial IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent OrdinaryResidueFactors
open MixedHeightOne MixedDivisorDegree MixedPrincipalSize MixedAffineFormula MixedWeightedExcess
open scoped Polynomial nonZeroDivisors WithZero

attribute [local instance] FractionRing.liftAlgebra
variable {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

variable {ι k : Type*} [Field k] [Finite ι] [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A]
    [FaithfulSMul (Seed ι k) A] [Algebra (Seed ι k) B] [IsScalarTower (Seed ι k) A B]
    [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

/-- The summed inequality in the actual degree normalization. Individual
contents may be chosen independently at each prime, and only fibres over
the marked input are tested. -/
theorem marked_weighted_norm (y : B) {m n R : ℕ} {f : A} (hf : f ≠ 0)
    (hr : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hNZ : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∀ Q : Fibre P B,
      algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) ≠ 0 →
      n ≤ (residuePolynomial (closedPoint P) Q (algebraMap B (Stage P B) y)).natDegree)
    (hZ : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∀ s : Finset (Fibre P B),
      (∀ Q ∈ s, algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) = 0) →
      ∑ Q ∈ s, Q.val.inertiaDeg (Base P) ≤ m)
    (q : A[X]) (hc : q.coeff 0 ≠ 0) (hn : q.natDegree < n) (hd : aeval y q ∣ algebraMap A B f) :
    ∃ s₀ : ℝ, s₀ ≤ size (ι := ι) (k := k) A q.leadingCoeff ∧
      (Module.finrank (FractionRing A) (FractionRing B) : ℝ) *
        (size (ι := ι) (k := k) B (aeval y q)-s₀) ≤
        (m : ℝ)*R*(size (ι := ι) (k := k) A (q.coeff 0) - s₀) := by
  apply protected_excess (ι := ι) (k := k) A B f q.leadingCoeff (q.coeff 0) _ hf
    (leadingCoeff_ne_zero.mpr (fun h => hc (by simp [h]))) hc hd _ (by positivity)
  intro P hP
  exact marked_affine_norm_order P y (hred P hP) (hNZ P hP) (hZ P hP) hf (hr P hP) q hc hn hd

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
