import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBlockReturn
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNextProjection
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn

/-! # The moving finite projection on a single marked component -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Module Polynomial MixedRoundPreparation MixedAdaptiveTower MixedProjection
open IdealEndpointProjection MixedPoints TwoEndpointProjection CharTwoCounterexample
open scoped MixedPrimeAlgebra Polynomial

variable {p s ℓ i : ℕ} [Fact p.Prime] {U : Type*} [Field U] [CharP U p] [Algebra (ZMod p) U]
  [Algebra (ConstantClosure p) U] {S : Subring U} {u : Fin s → S}
variable {Z : Stage p S ℓ i} {B : Prepared Z.base u} {q : ℕ} {H : MvPolynomial (Fin 4) (ConstantClosure p)}

private def primeMap {A D : Type*} [CommRing A] [CommRing D] [Algebra (ZMod p) A] [Algebra (ZMod p) D]
    (f : A →+* D) : A →ₐ[ZMod p] D :=
  ⟨f,fun z => RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) D)) z⟩

/-- The stage presentation fixes a single bound valid simultaneously for
every valuation of the common field and every old tag coefficient. -/
theorem exists_generator_bound (hℓ : 0 < ℓ) (T : Tags Z.base.A)
    (proj : MixedAdaptiveTower.Run.EndpointProjection Z.base u) :
    ∃ d : ℕ, ∀ (W : ValuationSubring U) (j : ℕ), j ∈ T.slots →
      (W.valuation (T.a j : U))^ℓ ≤ max (W.valuation (Z.base.endpoint : U))
        ((transverseMaximum W.valuation (fun l => (u l : U)))^ℓ) ^ d := by
  obtain ⟨d,hd⟩ := exists_marked_tag_degree (primeMap (p := p) Z.base.A.subtype) hℓ Z.base.endpoint
    (Subring.inclusion Z.base.inc ∘ u) T.slots T.a proj
  exact ⟨d,fun W => hd W (fun c => (W.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one W.valuation c))⟩

def TagBound (Z : Stage p S ℓ i) (B : Prepared Z.base u) : Prop :=
  ∀ (W : ValuationSubring U) (j : ℕ), j ∈ B.T.slots →
    (W.valuation (B.T.a j : U))^ℓ ≤ max (W.valuation (Z.base.endpoint : U))
      ((transverseMaximum W.valuation (fun l => (u l : U)))^ℓ) ^ B.request.generatorBound

variable [IsAlgClosed U]

omit [CharP U p] [Algebra (ZMod p) U] in
/-- The chosen marked equation supplies the quantitative value step in the
same field where the arithmetic component was embedded. -/
def Selected.valueStep (Y : Selected Z B q H) (hℓ : 0 < ℓ) (hb : TagBound Z B)
    (W : ValuationSubring U) :
    let ψ := (algebraMap (ConstantClosure p) U).comp Z.base.k.val.toRingHom
    MarkedStep W.valuation (Y.H' : U) (Y.y : U)
      (transverseForm ψ B.θ (fun j => (u j : U))) (transverseMaximum W.valuation (fun j => (u j : U)))
      ℓ B.weights.N B.weights.m := by
  let ψ := (algebraMap (ConstantClosure p) U).comp Z.base.k.val.toRingHom
  let φ := (algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom
  let := Y.finiteK
  let : Finite Y.K := Module.finite_of_finite Z.base.k
  have hφ : ∀ c, W.valuation (φ c) ≤ 1 := by
    let := φ.toAlgebra
    exact fun c => FiniteField.valuation_algebraMap_le_one W.valuation c
  have hW : (B.P.w : U) = transverseForm ψ B.θ (fun j => (u j : U)) ^ B.weights.N := by
    change Z.base.A.subtype ((∑ j : Fin s, oldConstant Z.base (B.θ ^ (j : ℕ)) *
      Subring.inclusion Z.base.inc (u j)) ^ B.weights.N) = _
    simp [transverseForm,oldConstant,ψ]
  have hd : B.request.generatorBound < B.weights.N := by
    have := B.weights.generator
    have := B.weights.positive
    omega
  have hdm : 4*B.request.generatorBound ≤ B.weights.m := by have := B.weights.m_large; omega
  have hH : 2*B.T.height < B.weights.m := by have := B.weights.m_large; omega
  have hNm : B.weights.N ≤ B.weights.m := by have := B.weights.shallow; omega
  apply markedStep_of_tagged φ hφ B.T.slots (fun j => (B.T.a j : U))
    Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2 (le_max_left _ _)
    hℓ Y.m_eq (Y.ordinary.trans hW) _ (fun j hj => ⟨B.T.positive j hj,B.T.le_height j hj⟩)
    (le_max_left _ _) hd hdm hH hNm B.weights.n_large
  intro j hj
  rw [Y.split]
  exact hb W j hj

theorem Selected.finite_projection (Y : Selected Z B q H) [Algebra.FiniteType ℤ S]
    (hℓ : 0 < ℓ) (old : MixedAdaptiveTower.Run.EndpointProjection Z.base u) (hb : TagBound Z B) :
    Module.Finite (Algebra.adjoin (ZMod p) (insert Y.H' (Set.range (Subring.inclusion (Z.base.inc.trans Y.inc) ∘ u)))) Y.A := by
  let ψ := (algebraMap (ConstantClosure p) U).comp Z.base.k.val.toRingHom
  let : Algebra.FiniteType ℤ Y.A := finiteType_of_inclusion (Z.base.inc.trans Y.inc) (Y.finiteA.comp Z.base.finiteA)
  let : Algebra.FiniteType (ZMod p) Y.A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [Subsingleton.elim ((algebraMap (ZMod p) Y.A).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ Y.A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply finite_over_next_marked_endpoint (primeMap (p := p) (Subring.inclusion Y.inc))
    (primeMap (p := p) Y.A.subtype) Subtype.val_injective Y.finiteA.to_isIntegral
    (Subring.inclusion Z.base.inc ∘ u) Z.base.endpoint Y.H' Y.y hℓ (Subtype.ext Y.split.symm)
    ψ B.θ _ old (fun W _ => Y.valueStep hℓ hb W)
  intro W c
  let := ψ.toAlgebra
  exact FiniteField.valuation_algebraMap_le_one W.valuation c

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
