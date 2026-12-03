import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryPole
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization

/-!
# The balanced step in a specified geometric affine image

An isomorphism over the old ring identifies the fraction fields over the
old function field and the normalized hyperplane fibres over the seed.
The retained endpoint keeps its size and its positive boundary pole.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

open AffinePerfection IsDedekindDomain MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm
open CharTwoCounterexample BalancedCover
open scoped nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra

variable {ι k A B : Type} [Field k] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
local notation "S" => Seed ι k
local notation "K₀" => FractionRing S
local notation "K₁" => FractionRing A
local notation "K₂" => FractionRing B

/-- A balanced presentation identified over A with the actual next
ring B supplies every boundary and weighted-size input for the following
round. The existing size cutoff also descends in this very same B. -/
theorem balanced_in_model (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q)
    (f : A) {p L : ℕ} (H : MixedBalanced.NormalStep (ι := ι) (k := k) A f p L)
    (η : FactorCover.Ring f (p*L-smallExponent p L) (smallExponent p L) ≃ₐ[A] B) :
    ∃ (normal : IsIntegrallyClosed B) (free : Module.Free A B) (fin : Module.Finite A B)
      (fins : Module.Finite S B) (sep : Algebra.IsSeparable K₁ K₂),
      letI := normal
      letI := free
      letI := fin
      letI := fins
      letI := sep
      letI : Algebra.IsSeparable K₀ K₂ := .trans K₀ K₁ K₂
      Module.finrank K₁ K₂ = p*L ∧
      (∃ T : BoundaryFibre (ι := ι) (k := k) B, (∀ t, t = T) ∧
        ∀ a : A, 0 < boundaryPole A Q a → 0 < boundaryPole B T (algebraMap A B a)) ∧
      (∀ a : A, a ≠ 0 → size (ι := ι) (k := k) B (algebraMap A B a) = size (ι := ι) (k := k) A a) ∧
      ∀ b : B, size (ι := ι) (k := k) B b ≤ 1 → b ∈ Set.range (algebraMap A B) := by
  let C := FactorCover.Ring f (p*L-smallExponent p L) (smallExponent p L)
  obtain ⟨hdom,hn,hfr,hfi,het,hfaith,ht,hfis,hfs,hs,hd,⟨q,hu⟩,hsmall⟩ := H
  have hnorm : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv (R := C) η.toRingEquiv
  have hfree : Module.Free A B := Module.Free.of_equiv η.toLinearEquiv
  have hfinite : Module.Finite A B := Module.Finite.equiv η.toLinearEquiv
  have hfiniteS : Module.Finite S B := Module.Finite.trans A B
  let F := IsFractionRing.fieldEquivOfAlgEquiv K₁ (FractionRing C) K₂ η
  have hsep : Algebra.IsSeparable K₁ K₂ := AlgEquiv.Algebra.isSeparable F
  have : Algebra.IsSeparable K₀ (FractionRing C) := .trans K₀ K₁ (FractionRing C)
  have : Algebra.IsSeparable K₀ K₂ := .trans K₀ K₁ K₂
  obtain ⟨T,hT⟩ := unique_hyperplane_of_equiv (η.restrictScalars S) q hu
  refine ⟨hnorm,hfree,hfinite,hfiniteS,hsep,F.toLinearEquiv.finrank_eq.symm.trans hd,
    ⟨T,hT,retained_positive Q hq T hT⟩,MixedSizeTower.size_algebraMap (ι := ι) (k := k) A B,?_⟩
  intro b hb
  have hy : size (ι := ι) (k := k) C (η.symm b) ≤ 1 := by
    rw [← MixedOrdinaryExcess.size_equiv (η.restrictScalars S) (η.symm b)]
    simpa using hb
  obtain ⟨a,ha⟩ := hsmall _ hy
  exact ⟨a,by simpa using congrArg η ha⟩

end HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary
