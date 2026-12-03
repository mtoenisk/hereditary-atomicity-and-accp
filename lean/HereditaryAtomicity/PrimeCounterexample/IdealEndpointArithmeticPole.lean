import HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointSize

/-! # An intrinsic positive pole on the raw arithmetic fraction field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival

open MixedPrincipalSize MixedDivisorDegree MixedEndpoints
open scoped WithZero nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra
variable {ι k₀ k A B : Type} [Finite ι] [Nonempty ι] [Field k₀] [Field k]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra k₀ A] [Algebra k₀ B] [Algebra k₀ k] [Algebra.IsIntegral k₀ k]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra k B] [IsScalarTower k (Seed ι k) B] [IsScalarTower k₀ k B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

omit [Finite ι] in
/-- Restrict the unique geometric pole to the actual raw fraction field.
Every nonalgebraic raw function has strictly positive integral pole there,
which bounds extraction of its characteristic-power roots. -/
theorem arithmetic_pole_of_boundary (j : A →ₐ[k₀] B) (hj : Function.Injective j)
    (Q : BoundaryFibre (ι := ι) (k := k) B) (unique : ∀ t, t=Q) :
    ∃ v : Valuation (FractionRing A) ℤᵐ⁰,
      ∀ x : A, ¬IsIntegral k₀ x → 0 < (v (algebraMap A (FractionRing A) x)).log := by
  obtain ⟨v,hv⟩ := exists_arithmetic_pole B j.toRingHom hj Q unique
  refine ⟨v,fun x hx => ?_⟩
  have hne : j x ≠ 0 := fun he => hx (((map_eq_zero_iff _ hj).mp he) ▸ isIntegral_zero)
  have hsz : 0 < size (ι := ι) (k := k) B (j x) := by
    apply lt_of_le_of_ne ((length (ι := ι) (k := k) B).nonneg _ hne)
    intro eq
    have alg := MixedSizeConstants.isAlgebraic_of_size_zero B Q unique _ hne eq.symm
    exact hx ((isIntegral_algHom_iff j hj).mp (isIntegral_trans (j x) alg.isIntegral))
  exact hv x (fun h => hx (h ▸ isIntegral_zero)) hsz

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
