import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Invariant.Galois

/-! # Lifting specialized automorphisms through a finite Galois normalization

At a prime of the integral closure, the reduction of a lifted generic
automorphism agrees on every integral element with the given automorphism
of the residue fraction field. Distinct residual labels therefore detect
the permutation of any Galois-stable family of integral roots.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationNormalization

variable (A K L B : Type*) [CommRing A] [IsIntegrallyClosed A]
  [Field K] [Field L] [CommRing B] [Algebra A K] [Algebra A B] [Algebra A L]
  [Algebra K L] [IsScalarTower A K L] [Algebra B L] [IsScalarTower A B L]
  [IsFractionRing A K] [IsFractionRing B L] [IsIntegralClosure B A L]
  [FiniteDimensional K L] [IsGalois K L]
variable (P : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P]
variable (k l : Type*) [Field k] [Field l]
  [Algebra (A ⧸ P) k] [Algebra (B ⧸ Q) l] [Algebra (A ⧸ P) l]
  [IsScalarTower (A ⧸ P) (B ⧸ Q) l] [Algebra k l] [IsScalarTower (A ⧸ P) k l]
  [IsFractionRing (A ⧸ P) k] [IsFractionRing (B ⧸ Q) l]

include A K L B P Q in
/-- The residue fraction field of a prime of the finite Galois normalization
is normal over the fraction field of the contracted prime. -/
theorem normal_residue : Normal k l := by
  let G := L ≃ₐ[K] L
  let : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction A K L B
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois A K L B
  have : P.IsPrime := Ideal.isPrime_of_liesOver Q P
  exact Ideal.IsFractionRing.normal G P Q k l

include P in
/-- Every residue-field automorphism is induced by a generic automorphism
preserving the chosen prime of the normalization. -/
theorem exists_lift (τ : l ≃ₐ[k] l) :
    ∃ σ : L ≃ₐ[K] L, (∀ x : B, galRestrict A K L B σ x ∈ Q ↔ x ∈ Q) ∧
      ∀ x : B, τ (algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q x)) =
        algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q (galRestrict A K L B σ x)) := by
  let G := L ≃ₐ[K] L
  let : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction A K L B
  have : SMulCommClass G A B := ⟨fun g a b => (galRestrict A K L B g).toLinearEquiv.map_smul a b⟩
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois A K L B
  obtain ⟨s, hs⟩ := IsFractionRing.stabilizerHom_surjective G P Q k l τ
  have action (x : B) : τ (algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q x)) =
      algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q (galRestrict A K L B s.val x)) := by
    rw [← hs]
    exact IsFractionRing.stabilizerHom_apply_apply_mk G P Q k l s x
  refine ⟨s.val, fun x => ?_, action⟩
  have zero (b : B) : algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q b) = 0 ↔ b ∈ Q :=
    (map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ Q) l)).trans Ideal.Quotient.eq_zero_iff_mem
  rw [← zero, ← action, map_eq_zero_iff τ τ.injective, zero]

include P in
/-- If the integral roots stay distinct after reduction, a permutation of
their residue labels induced by τ occurs on the generic roots themselves. -/
theorem exists_lift_on_roots {ι : Type*} (x : ι → B) (π : ι ≃ ι)
    (hx : Function.Injective fun i => algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q (x i)))
    (hstable : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, σ (algebraMap B L (x i)) = algebraMap B L (x j))
    (τ : l ≃ₐ[k] l)
    (hτ : ∀ i, τ (algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q (x i))) =
      algebraMap (B ⧸ Q) l (Ideal.Quotient.mk Q (x (π i)))) :
    ∃ σ : L ≃ₐ[K] L, (∀ b : B, galRestrict A K L B σ b ∈ Q ↔ b ∈ Q) ∧
      ∀ i, σ (algebraMap B L (x i)) = algebraMap B L (x (π i)) := by
  obtain ⟨σ, hQ, hσ⟩ := exists_lift A K L B P Q k l τ
  refine ⟨σ, hQ, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hstable σ i
  have he : galRestrict A K L B σ (x i) = x j :=
    IsFractionRing.injective B L ((algebraMap_galRestrict_apply A σ (x i)).trans hj)
  have hcomp := (hσ (x i)).symm.trans (hτ i)
  rw [he] at hcomp
  exact (hx hcomp) ▸ hj

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationNormalization
