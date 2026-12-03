import HereditaryAtomicity.PrimeCounterexample.MixedAffineTwistPoints
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The affine twist by a finite-order deck transformation

Over a finite field, Frobenius generates the Galois group. Giving its
action on the sheet algebra yields a descended affine scheme. Its rational
points satisfy the usual Frobenius equation and extending its constants
recovers the original sheet algebra.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
variable {B : Type*} [CommRing B] [Algebra K B]

local notation "Fr" => FiniteField.frobeniusAlgEquivOfAlgebraic K E

private def frobeniusIndex (σ : E ≃ₐ[K] E) : ℕ :=
  ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ).choose.val

private theorem pow_frobeniusIndex (σ : E ≃ₐ[K] E) : Fr ^ frobeniusIndex K E σ = σ :=
  ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ).choose_spec

/-- The Galois representation sending Frobenius to the specified deck map. -/
def deckRepresentation (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) :
    (E ≃ₐ[K] E) →* (B ≃ₐ[K] B) := by
  have agree (σ : E ≃ₐ[K] E) (n : ℕ) (h : Fr ^ n = σ) :
      τ ^ frobeniusIndex K E σ = τ ^ n := by
    have he := (pow_frobeniusIndex K E σ).trans h.symm
    exact pow_eq_pow_of_modEq (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E ▸
      (pow_eq_pow_iff_modEq.mp he)) hτ
  exact {
    toFun := fun σ => τ ^ frobeniusIndex K E σ
    map_one' := (agree 1 0 (pow_zero Fr)).trans (pow_zero τ)
    map_mul' := fun σ η => (agree (σ*η) (frobeniusIndex K E σ + frobeniusIndex K E η) (by
      rw [pow_add, pow_frobeniusIndex, pow_frobeniusIndex])).trans
        (pow_add τ (frobeniusIndex K E σ) (frobeniusIndex K E η)) }

theorem deckRepresentation_frobenius (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) :
    deckRepresentation K E τ hτ Fr = τ := by
  change τ ^ frobeniusIndex K E Fr = τ
  have he := (pow_frobeniusIndex K E Fr).trans (pow_one Fr).symm
  exact (pow_eq_pow_of_modEq (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E ▸
    (pow_eq_pow_iff_modEq.mp he)) hτ).trans (pow_one τ)

/-- Galois acts on both coefficients and sheets. -/
def diagonalAction (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) :
    Action K E (E ⊗[K] B) where
  act := {
    toFun := fun σ => Algebra.TensorProduct.congr σ (deckRepresentation K E τ hτ σ)
    map_one' := by
      rw [map_one]
      exact Algebra.TensorProduct.congr_refl
    map_mul' := fun σ η => by
      apply AlgEquiv.coe_toAlgHom_injective
      apply Algebra.TensorProduct.ext'
      intro t b
      simp [AlgEquiv.mul_apply] }
  onConstants := fun σ t => by
    change Algebra.TensorProduct.congr σ (deckRepresentation K E τ hτ σ)
      (t ⊗ₜ[K] 1) = σ t ⊗ₜ[K] 1
    simp

/-- Over any further extension of the splitting constants, the affine twist
and the original chart have isomorphic coordinate algebras. -/
def geometricEquiv (Ω : Type*) [CommRing Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) :
    Ω ⊗[K] fixed (diagonalAction K E τ hτ) ≃ₐ[Ω] Ω ⊗[K] B :=
  (furtherBaseChangeEquiv (diagonalAction K E τ hτ) Ω).trans
    (Algebra.TensorProduct.cancelBaseChange K E Ω Ω B)

theorem equivariant_iff_deck (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1)
    (f : E ⊗[K] B →ₐ[E] E) :
    (∀ σ a, f ((diagonalAction K E τ hτ).act σ a) = σ (f a)) ↔
      ∀ b, f (1 ⊗ₜ[K] τ b) = (f (1 ⊗ₜ[K] b)) ^ Fintype.card K := by
  let ρ := diagonalAction K E τ hτ
  constructor
  · intro h b
    have hh := h Fr (1 ⊗ₜ[K] b)
    change f (Fr 1 ⊗ₜ[K] deckRepresentation K E τ hτ Fr b) =
      (f (1 ⊗ₜ[K] b)) ^ Fintype.card K at hh
    simpa only [map_one, deckRepresentation_frobenius] using hh
  · intro h
    have hf (a : E ⊗[K] B) : f (ρ.act Fr a) = Fr (f a) := by
      induction a using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t b =>
        change f (Algebra.TensorProduct.congr Fr (deckRepresentation K E τ hτ Fr) (t ⊗ₜ[K] b)) = _
        rw [deckRepresentation_frobenius]
        change f (Fr t ⊗ₜ[K] τ b) = Fr (f (t ⊗ₜ[K] b))
        have ht (u : E) (v : B) : f (u ⊗ₜ[K] v) = u * f (1 ⊗ₜ[K] v) := by
          simpa [TensorProduct.smul_tmul', smul_eq_mul] using map_smul f u (1 ⊗ₜ[K] v)
        rw [ht (Fr t), h, ht t, map_mul]
        rfl
    intro σ a
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ
    change Fr ^ n.val = σ at hn
    rw [← hn, map_pow, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact (Function.Semiconj.iterate_right hf n.val a)

/-- Rational points of the twist are exactly affine points satisfying the
deck transformation equation with the actual q-power Frobenius. -/
def twistPointsEquiv (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) :
    (fixed (diagonalAction K E τ hτ) →ₐ[K] K) ≃
      {f : B →ₐ[K] E // ∀ b, f (τ b) = f b ^ Fintype.card K} :=
  (pointsEquiv (diagonalAction K E τ hτ)).trans
    (Equiv.subtypeEquiv (AlgHom.liftEquiv K E B E).symm fun f =>
      equivariant_iff_deck K E τ hτ f)

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
