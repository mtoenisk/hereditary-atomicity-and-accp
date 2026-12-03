import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection

/-! # Propagating both finite projections before choosing each generator bound -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedRoundPreparation MixedAdaptiveTower MixedProjection
open scoped MixedPrimeAlgebra Classical

variable {p s i : ℕ} [Fact p.Prime] {U : Type*} [Field U] [CharP U p] [Algebra (ZMod p) U]
    [Algebra (ConstantClosure p) U] {S : Subring U} {u : Fin s → S}

def Projected (A : Stage U) (inc : S ≤ A.ring) (u : Fin s → S) : Prop :=
  ∀ c, Algebra.IsIntegral (Algebra.adjoin (ZMod p)
    (insert (A.endpoint c) (Set.range (Subring.inclusion inc ∘ u)))) A.ring

omit [Algebra (ZMod p) U] [Algebra (ConstantClosure p) U] in
/-- An unchanged endpoint keeps its finite projection through a finite
preparation, including the colour left inactive by the ordinary step. -/
theorem projection_of_retained (A B : Stage U) (inc : S ≤ A.ring) (le : A.ring ≤ B.ring)
    (finite : (Subring.inclusion le).Finite) (h : Projected (p := p) A inc u) (c : Bool)
    (keep : (B.endpoint c : U) = A.endpoint c) :
    Algebra.IsIntegral (Algebra.adjoin (ZMod p)
      (insert (B.endpoint c) (Set.range (Subring.inclusion (inc.trans le) ∘ u)))) B.ring := by
  let D := Algebra.adjoin (ZMod p) (insert (B.endpoint c) (Set.range (Subring.inclusion (inc.trans le) ∘ u)))
  apply integral_over_mapped_coordinates (k := ZMod p) (Subring.inclusion le) finite.to_isIntegral _ (h c) D
  · intro z
    have eq : (Subring.inclusion le).comp (algebraMap (ZMod p) A.ring) = algebraMap (ZMod p) B.ring :=
      Subsingleton.elim _ _
    exact (RingHom.congr_fun eq z).symm ▸ D.algebraMap_mem z
  · rintro z (rfl | ⟨j,rfl⟩)
    · rw [show Subring.inclusion le (A.endpoint c) = B.endpoint c from Subtype.ext keep.symm]
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))

variable {Z : State p S i} {job : Option U}

omit [Algebra (ZMod p) U] in
theorem Plan.prepared_projection (Y : Plan Z u job) (h : Projected (p := p) Z.marked Z.inc u) :
    Projected (p := p) Y.prepared (Z.inc.trans Y.before.le) u :=
  fun c => projection_of_retained Z.marked Y.prepared Z.inc Y.before.le Y.finiteBefore h c (Y.before.keep c)

variable [Algebra.FiniteType ℤ S]

theorem Choice.next_projected (Y : Choice Z u job) (h : Projected (p := p) Z.marked Z.inc u)
    (bound : ∀ (W : ValuationSubring U) (j : ℕ), j ∈ Y.data.T.slots →
      W.valuation (Y.data.T.a j : U) ≤ max (W.valuation (Y.prepared.endpoint (colour i) : U))
        (transverseMaximum W.valuation (fun l => (u l : U))) ^ Y.data.request.generatorBound) :
    Projected (p := p) Y.next.marked Y.next.inc u := by
  have prep := Y.toPlan.prepared_projection h
  intro c
  by_cases eq : c = colour i
  · subst c
    have hd : Y.data.request.generatorBound < Y.data.weights.N := by
      have := Y.data.weights.generator
      have := Y.data.weights.positive
      omega
    have hm : 4*Y.data.request.generatorBound ≤ Y.data.weights.m := by have := Y.data.weights.m_large; omega
    have f := Y.chosen.finite_over_endpoint (prep (colour i)) Y.data.request.generatorBound hd hm bound
    rw [Y.coordinate]
    exact @Algebra.IsIntegral.of_finite _ _ _ _ _ f
  · exact projection_of_retained Y.prepared Y.next.marked _ Y.chosen.inc Y.chosen.finiteA prep c (Y.retained eq)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
