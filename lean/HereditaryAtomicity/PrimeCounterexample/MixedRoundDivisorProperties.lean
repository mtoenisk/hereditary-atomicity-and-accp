import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedOrders
import Mathlib.RingTheory.RingHom.Etale

/-! # Local divisor estimates on an ordinary or a balanced geometric inclusion -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open AffinePerfection MixedDivisorDegree MixedDivisorMarking MixedPrincipalSize MixedAffineFormula MixedZeroOrders

variable {ι k T U : Type*} [Field k] [CommRing T] [Nontrivial T] [Field U] [Algebra (Seed ι k) U]

/-- Local ordinary fibre and divisor properties in two named subrings. -/
def OrdinaryDivisorRound [Algebra T (Seed ι k)] (A B : Subalgebra (Seed ι k) U) (t : U) (enum : ℕ → T)
    (i m n : ℕ) (eSize : ℝ) : Prop :=
  ∀ (h : A ≤ B) [IsNoetherianRing A] [Algebra T A] [IsScalarTower T (Seed ι k) A] [FaithfulSMul T A]
    [IsIntegrallyClosed A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [IsIntegrallyClosed B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B],
    (∀ P ∈ marked A enum i, (P.val.asIdeal.map (Subalgebra.inclusion h).toRingHom).IsRadical) ∧
    ∀ (f : A) (g : B) (R : ℕ), f ≠ 0 → g ∣ Subalgebra.inclusion h f →
      size (ι := ι) (k := k) B g < 1 → 2*m*R ≤ m+n →
      2*size (ι := ι) (k := k) A f < m*eSize →
      (∀ P : Zeros f, P.val ∈ marked A enum i ∧ affineOrder A P.val f ≤ (R : ℤ)) →
      ∃ (b : A) (d : ℕ), b ∣ f ∧ d ≤ R ∧ (g : U) = (b : U)*t^d

/-- A refinement is finite étale on the affine part and introduces no new element below the gap. -/
def RefinementDivisorRound (A B : Subalgebra (Seed ι k) U) : Prop :=
  ∀ (h : A ≤ B) [IsIntegrallyClosed B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B],
    (Subalgebra.inclusion h).toRingHom.Flat ∧ (Subalgebra.inclusion h).toRingHom.Etale ∧
    ∀ g : B, (g : U) ∉ A → 1 ≤ size (ι := ι) (k := k) B g

/-- The literal old ring is an admissible refinement when the construction
makes no repair. -/
theorem RefinementDivisorRound.refl (A : Subalgebra (Seed ι k) U) : RefinementDivisorRound A A := by
  intro h _ _ _
  exact ⟨RingHom.Flat.id A, RingHom.Etale.of_bijective Function.bijective_id,
    fun g hg => (hg g.property).elim⟩

/-- A balanced cover supplies the half-step floor from its normalized
small-element theorem and its finite étale affine map. -/
theorem RefinementDivisorRound.of_gap (A B : Subalgebra (Seed ι k) U) (h : A ≤ B)
    (he : (Subalgebra.inclusion h).toRingHom.Etale)
    (gap : ∀ [IsIntegrallyClosed B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
      (b : B), size (ι := ι) (k := k) B b ≤ 1 → (b : U) ∈ A) : RefinementDivisorRound A B := by
  intro _ _ _ _
  let j := (Subalgebra.inclusion h).toRingHom
  let := j.toAlgebra
  let : Algebra.Etale A B := he
  have hf : j.Flat := (RingHom.flat_algebraMap_iff (R := A) (S := B)).mpr inferInstance
  exact ⟨hf,he,fun g hg => le_of_not_gt fun hs => hg (gap g hs.le)⟩


end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run
