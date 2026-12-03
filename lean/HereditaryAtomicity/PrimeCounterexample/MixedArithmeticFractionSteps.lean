import HereditaryAtomicity.PrimeCounterexample.MixedFairSplits

/-! # Separability through the arithmetic ordinary component and its finite refinement -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

variable {U : Type*} [Field U] {A B C : Subring U}

/-- The fraction field map determined by an inclusion in the common ambient field. -/
def inclusionFraction (h : A ≤ B) : FractionRing A →+* FractionRing B :=
  IsFractionRing.lift (g := (algebraMap B (FractionRing B)).comp (Subring.inclusion h))
    ((IsFractionRing.injective B (FractionRing B)).comp (Subring.inclusion_injective h))

theorem inclusionFraction_old (h : A ≤ B) (x : A) :
    inclusionFraction h (algebraMap A _ x) = algebraMap B _ (Subring.inclusion h x) :=
  IsFractionRing.lift_algebraMap _ _

def SeparableInclusion (h : A ≤ B) : Prop :=
  let := (inclusionFraction h).toAlgebra
  Algebra.IsSeparable (FractionRing A) (FractionRing B)

theorem SeparableInclusion.refl (A : Subring U) : SeparableInclusion (le_refl A) := by
  have hm : inclusionFraction (le_refl A) = RingHom.id (FractionRing A) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    exact inclusionFraction_old _ x
  have he : (inclusionFraction (le_refl A)).toAlgebra = Algebra.id (FractionRing A) :=
    Algebra.algebra_ext _ _ (DFunLike.congr_fun hm)
  unfold SeparableInclusion
  dsimp only
  rw [he]
  infer_instance

theorem SeparableInclusion.trans (h : A ≤ B) (h' : B ≤ C)
    (s : SeparableInclusion h) (s' : SeparableInclusion h') : SeparableInclusion (h.trans h') := by
  let := (inclusionFraction h).toAlgebra
  let := (inclusionFraction h').toAlgebra
  let := (inclusionFraction (h.trans h')).toAlgebra
  have : IsScalarTower (FractionRing A) (FractionRing B) (FractionRing C) := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change inclusionFraction (h.trans h') (algebraMap A _ x) =
      inclusionFraction h' (inclusionFraction h (algebraMap A _ x))
    rw [inclusionFraction_old, inclusionFraction_old, inclusionFraction_old]
    rfl
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) := s
  have : Algebra.IsSeparable (FractionRing B) (FractionRing C) := s'
  exact Algebra.IsSeparable.trans (FractionRing A) (FractionRing B) (FractionRing C)

attribute [local instance] FractionRing.liftAlgebra in
/-- Local models express separability for their usual fraction algebra. When
the base algebra map is the physical inclusion this gives `SeparableInclusion`. -/
theorem separableInclusion_of_fractionAlgebra (h : A ≤ B) [Algebra A B] [FaithfulSMul A B]
    (he : algebraMap A B = Subring.inclusion h)
    (hs : Algebra.IsSeparable (FractionRing A) (FractionRing B)) : SeparableInclusion h := by
  let K := FractionRing A
  let L := FractionRing B
  have hmaps : (algebraMap K L) = inclusionFraction h := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change algebraMap K L (algebraMap A K x) = inclusionFraction h (algebraMap A K x)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L,
      he, inclusionFraction_old]
  have heq : (FractionRing.liftAlgebra A L) = (inclusionFraction h).toAlgebra :=
    Algebra.algebra_ext _ _ (DFunLike.congr_fun hmaps)
  unfold SeparableInclusion
  dsimp only
  rw [← heq]
  exact hs

namespace Run
variable {p s : ℕ} [Fact p.Prime] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

theorem selected_le_next (i : ℕ) : (V.round i).chosen.A ≤ V.ring (i+1) := by
  change _ ≤ (V.state (i+1)).A
  rw [V.next_eq i]
  exact (V.post i).inc

/-- Both actual half-step certificates give the adjacent field extension
that propagates primitive requests in the fair arithmetic run. -/
theorem fractionStep_separable_of_halves
    (ordinary : ∀ i, SeparableInclusion (V.round i).chosen.inc)
    (post : ∀ i, SeparableInclusion (V.post i).inc) (i : ℕ) :
    let := (V.fractionStep i).toAlgebra
    Algebra.IsSeparable (FractionRing (V.ring i)) (FractionRing (V.ring (i+1))) := by
  have move {B C D : Subring U} (he : C = D) {h : B ≤ C} {j : B ≤ D}
      (hs : SeparableInclusion h) : SeparableInclusion j := by subst D; exact hs
  have hpost : SeparableInclusion (V.selected_le_next i) :=
    move (congrArg State.A (V.next_eq i)).symm (post i)
  exact SeparableInclusion.trans _ _ (ordinary i) hpost

end Run

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
