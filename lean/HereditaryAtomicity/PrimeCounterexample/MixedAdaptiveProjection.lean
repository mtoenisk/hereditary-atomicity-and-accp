import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedReverseProjection
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedValue
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.Algebra.CharP.Subring
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

/-! # Reverse finite projection of a selected mixed arithmetic component

The old tag degree is computed over the prime field on the completed affine
stage. The changed constants are finite, so the chosen cubic has bounded
coefficients at every valuation of the fixed common overfield.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedProjection MixedRoundPreparation

open scoped MixedPrimeAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [CharP U p] [Algebra (ZMod p) U]
  [Algebra (AlgebraicClosure (ZMod p)) U] {S : Subring U} {s i : ℕ}
  {Z : State p S i} {u : Fin s → S}

private def primeHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B :=
  ⟨f,fun z => RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
    (algebraMap (ZMod p) B)) z⟩

/-- The old stage finite over its current endpoint projection supplies the
common degree for the actual chosen tag family before choosing any weights. -/
theorem exists_tag_degree (T : Tags Z.A)
    (hold : Algebra.IsIntegral (Algebra.adjoin (ZMod p)
      (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A) :
    ∃ d : ℕ, ∀ (W : ValuationSubring U) (j : ℕ), j ∈ T.slots →
      W.valuation (T.a j : U) ≤ max (W.valuation (Z.endpoint : U))
        (transverseMaximum W.valuation (fun l => (u l : U))) ^ d := by
  classical
  let f := primeHom (p := p) Z.A.subtype
  obtain ⟨d,hd⟩ := exists_degree_for_finite_coefficients f _ (T.slots.image T.a)
    (fun z _ => hold.isIntegral z)
  refine ⟨d,fun W j hj => ?_⟩
  let B := max (W.valuation (Z.endpoint : U)) (transverseMaximum W.valuation (fun l => (u l : U)))
  apply hd W B ((le_max_left 1 _).trans (le_max_right _ _))
    (fun c => (W.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one W.valuation c))
    _ _ (Finset.mem_image_of_mem _ hj)
  rintro a (rfl | ⟨l,rfl⟩)
  · exact le_max_left _ _
  · exact (le_transverseMaximum W.valuation (fun j => (u j : U)) l).trans (le_max_right _ _)

variable {B : Prepared Z u} {H : MvPolynomial (Fin 4) (AlgebraicClosure (ZMod p))}

/-- The literal subring selected by the arithmetic step is finite over its
new endpoint and the retained seed coordinates. -/
theorem Selected.finite_over_endpoint (Y : Selected B H) [Algebra.FiniteType ℤ S]
    (hold : Algebra.IsIntegral (Algebra.adjoin (ZMod p)
      (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A)
    (d : ℕ) (hd : d < B.weights.N) (hdm : 4*d ≤ B.weights.m)
    (ha : ∀ (W : ValuationSubring U) (j : ℕ), j ∈ B.T.slots →
      W.valuation (B.T.a j : U) ≤ max (W.valuation (Z.endpoint : U))
        (transverseMaximum W.valuation (fun l => (u l : U))) ^ d) :
    Module.Finite (Algebra.adjoin (ZMod p)
      (insert Y.x (Set.range (Subring.inclusion (Z.inc.trans Y.inc) ∘ u)))) Y.A := by
  let := Y.finiteK
  let : Finite Y.K := Module.finite_of_finite Z.k
  let φ := (algebraMap (AlgebraicClosure (ZMod p)) U).comp Y.K.val.toRingHom
  let ψ := (algebraMap (AlgebraicClosure (ZMod p)) U).comp Z.k.val.toRingHom
  have hψ (W : ValuationSubring U) (z : Z.k) : W.valuation (ψ z) ≤ 1 := by
    let := ψ.toAlgebra
    exact FiniteField.valuation_algebraMap_le_one W.valuation z
  have hφ (W : ValuationSubring U) (z : Y.K) : W.valuation (φ z) ≤ 1 := by
    let := φ.toAlgebra
    exact FiniteField.valuation_algebraMap_le_one W.valuation z
  let : Algebra.FiniteType ℤ Y.A := finiteType_of_inclusion (Z.inc.trans Y.inc)
    (Y.finiteA.comp Z.finiteA)
  let : Algebra.FiniteType (ZMod p) Y.A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [Subsingleton.elim ((algebraMap (ZMod p) Y.A).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ Y.A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply finite_over_next_endpoint (primeHom (p := p) (Subring.inclusion Y.inc))
    (primeHom (p := p) Y.A.subtype) Subtype.val_injective Y.finiteA.to_isIntegral
    (Subring.inclusion Z.inc ∘ u) Z.endpoint Y.x Y.y ψ B.θ hψ hold
  intro W _
  have hH : 2*B.T.height < B.weights.m := by have := B.weights.m_large; omega
  have hNm : B.weights.N ≤ B.weights.m := by have := B.weights.shallow; omega
  apply ordinaryValueStep_of_tagged W.valuation φ (hφ W) B.T.slots (fun j => (B.T.a j : U))
    Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2 (le_max_left _ _) Y.split _ (ha W)
    (fun j hj => ⟨B.T.positive j hj,B.T.le_height j hj⟩) (le_max_left _ _)
    hd hdm hH hNm B.weights.n_large
  have hw : (B.P.w : U) = transverseForm ψ B.θ (fun j => (u j : U)) ^ B.weights.N := by
    change Z.A.subtype ((∑ j : Fin s, oldConstant Z (B.θ ^ (j : ℕ)) *
      Subring.inclusion Z.inc (u j)) ^ B.weights.N) = _
    simp [transverseForm,oldConstant,ψ]
  exact Y.ordinary.trans hw

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
