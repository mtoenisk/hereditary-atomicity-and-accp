import HereditaryAtomicity.PrimeCounterexample.MixedTwistOverFiniteFields

/-! # Descent of a labelled chart defined over the splitting constants -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

variable {K E A : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]

private abbrev frob := FiniteField.frobeniusAlgEquivOfAlgebraic K E

/-- The linear algebra action of Frobenius on a chart over the splitting
constants, accounting for both the sheet permutation and coefficient action. -/
def cyclicAction (τ : A ≃ₐ[K] A) (hτ : τ ^ Module.finrank K E = 1)
    (hc : ∀ u, τ (algebraMap E A u) = algebraMap E A (frob (K := K) (E := E) u)) :
    Action K E A where
  act := deckRepresentation K E τ hτ
  onConstants σ u := by
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective σ
    change frob ^ n.val = σ at hn
    rw [← hn, map_pow, deckRepresentation_frobenius, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact (Function.Semiconj.iterate_right (fun t => (hc t).symm) n.val u).symm

variable {F Ω : Type*} [Field F] [Fintype F] [Field Ω] [Fintype Ω] [Algebra K F]
  [Algebra K Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower K E Ω] [IsScalarTower K F Ω]

/-- Over the chosen progression the fixed K-form is represented by the
single q_F-power equation on the actual E-chart. -/
def cyclicPointsOverEquiv (τ : A ≃ₐ[K] A) (hτ : τ ^ Module.finrank K E = 1)
    (hc : ∀ u, τ (algebraMap E A u) =
      algebraMap E A (FiniteField.frobeniusAlgEquivOfAlgebraic K E u))
    {m : ℕ} (hm : τ ^ m = 1) (hN : Module.finrank K F ≡ 1 [MOD m]) :
    (fixed (cyclicAction τ hτ hc) →ₐ[K] F) ≃
      {f : A →ₐ[E] Ω // ∀ a, f (τ a) = f a ^ Fintype.card F} := by
  let R : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[K] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
  let G := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  let ρ := cyclicAction τ hτ hc
  have hG : ρ.act (R G) = τ := deck_restriction_eq_of_modEq K E F Ω τ hτ hm hN
  refine (normalPointsOverEquiv (F := F) (Ω := Ω) ρ).trans (Equiv.subtypeEquivRight fun f => ?_)
  change (∀ η a, f (ρ.act (R η) a) = η (f a)) ↔ _
  constructor
  · intro h a
    have he := h G a
    rw [hG] at he
    exact he
  · intro h η a
    have hg : Function.Semiconj f (ρ.act (R G)) G := hG ▸ h
    obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F Ω).surjective η
    change G ^ j.val = η at hj
    rw [← hj, map_pow, map_pow, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact hg.iterate_right j.val a

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
