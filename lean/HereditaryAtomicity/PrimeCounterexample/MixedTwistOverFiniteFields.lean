import HereditaryAtomicity.PrimeCounterexample.MixedAffineExtensionPoints
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteFieldTwist

/-! # Frobenius on a fixed twist over growing constant fields -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable (K E F Ω : Type*) [Field K] [Field E] [Field F] [Field Ω] [Fintype K]
  [Fintype E] [Fintype F] [Fintype Ω] [Algebra K F] [Algebra K E] [Algebra K Ω]
  [Algebra F Ω] [Algebra E Ω] [IsScalarTower K F Ω] [IsScalarTower K E Ω]

/-- Frobenius over a larger constant field restricts to the corresponding
power of Frobenius on the fixed splitting constants. -/
theorem restrict_frobenius_eq_pow :
    (((FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).restrictScalars K).restrictNormal E) =
      FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ Module.finrank K F := by
  ext t
  apply (algebraMap E Ω).injective
  rw [AlgEquiv.restrictNormal_commutes]
  change (algebraMap E Ω t) ^ Fintype.card F =
    algebraMap E Ω ((FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ Module.finrank K F) t)
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    map_pow, Module.card_eq_pow_finrank (K := K) (V := F)]

/-- On the chosen arithmetic progression the fixed affine form tests the
original deck transformation over every extension in the progression. -/
theorem deck_restriction_eq_of_modEq {B : Type*} [CommRing B] [Algebra K B]
    (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) {m : ℕ} (hm : τ ^ m = 1)
    (hN : Module.finrank K F ≡ 1 [MOD m]) :
    deckRepresentation K E τ hτ
      (((FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).restrictScalars K).restrictNormal E) = τ := by
  rw [restrict_frobenius_eq_pow, map_pow, deckRepresentation_frobenius]
  exact (pow_eq_pow_of_modEq hN hm).trans (pow_one τ)

/-- A single affine twist over K supplies the prescribed twisted geometric
points over every finite extension F in the selected progression. -/
def growingFieldTwistPoints {B : Type*} [CommRing B] [Algebra K B]
    (τ : B ≃ₐ[K] B) (hτ : τ ^ Module.finrank K E = 1) {m : ℕ} (hm : τ ^ m = 1)
    (hN : Module.finrank K F ≡ 1 [MOD m]) :
    (fixed (diagonalAction K E τ hτ) →ₐ[K] F) ≃
      {f : B →ₐ[K] Ω // ∀ b, f (τ b) = f b ^ Fintype.card F} := by
  let ρ := diagonalAction K E τ hτ
  let R : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[K] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
  let G := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  have ht : deckRepresentation K E τ hτ (R G) = τ :=
    deck_restriction_eq_of_modEq K E F Ω τ hτ hm hN
  refine (normalPointsOverEquiv (F := F) (Ω := Ω) ρ).trans
    (Equiv.subtypeEquiv (AlgHom.liftEquiv K E B Ω).symm fun f => ?_)
  change (∀ g a, f (ρ.act (R g) a) = g (f a)) ↔
    ∀ b, f (1 ⊗ₜ[K] τ b) = f (1 ⊗ₜ[K] b) ^ Fintype.card F
  constructor
  · intro h b
    have h' := h G (1 ⊗ₜ[K] b)
    change f (R G 1 ⊗ₜ[K] deckRepresentation K E τ hτ (R G) b) =
      f (1 ⊗ₜ[K] b) ^ Fintype.card F at h'
    simpa only [map_one, ht] using h'
  · intro h g a
    have hg : Function.Semiconj f (ρ.act (R G)) G := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t b =>
        have ev (u : E) (v : B) : f (u ⊗ₜ[K] v) = algebraMap E Ω u * f (1 ⊗ₜ[K] v) := by
          simpa [TensorProduct.smul_tmul', Algebra.smul_def] using map_smul f u (1 ⊗ₜ[K] v)
        have he : algebraMap E Ω (R G t) = G (algebraMap E Ω t) :=
          (G.restrictScalars K).restrictNormal_commutes E t
        change f (R G t ⊗ₜ[K] deckRepresentation K E τ hτ (R G) b) = G (f (t ⊗ₜ[K] b))
        rw [ht, ev (R G t) (τ b), h, ev t b, map_mul, he]
        rfl
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F Ω).surjective g
    change G ^ n.val = g at hn
    rw [← hn, map_pow, map_pow, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact hg.iterate_right n.val a

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
