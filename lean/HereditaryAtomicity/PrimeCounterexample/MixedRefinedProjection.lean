import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection

/-! # Keeping the moving projection through an intervening finite arithmetic extension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped MixedPrimeAlgebra
open MixedProjection MixedRoundPreparation

variable {p s i : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] {S : Subring U} {Z : State p S i}

theorem Refinement.finite_over_endpoint (P : Refinement Z) (u : Fin s → S)
    [Algebra.FiniteType ℤ S] (h : Module.Finite (Algebra.adjoin (ZMod p)
      (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A) :
    Module.Finite (Algebra.adjoin (ZMod p) (insert P.enlarge.endpoint
      (Set.range (Subring.inclusion P.enlarge.inc ∘ u)))) P.enlarge.A := by
  let := h
  let e : P.ring := Subring.inclusion P.inc Z.endpoint
  let us : Fin s → P.ring := Subring.inclusion P.enlarge.inc ∘ u
  let C : Subalgebra (ZMod p) P.ring := Algebra.adjoin (ZMod p) (insert e (Set.range us))
  change Module.Finite C P.ring
  let : Algebra.FiniteType ℤ P.ring := finiteType_of_inclusion P.enlarge.inc P.enlarge.finiteA
  let : Algebra.FiniteType (ZMod p) P.ring := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨integral_over_mapped_coordinates (k := ZMod p) (Subring.inclusion P.inc) P.finite.to_isIntegral
    (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u))) inferInstance C ?_ ?_,
    Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) C P.ring⟩
  · intro c
    have eq : (Subring.inclusion P.inc).comp (algebraMap (ZMod p) Z.A) = algebraMap (ZMod p) P.ring :=
      Subsingleton.elim _ _
    exact (RingHom.congr_fun eq c).symm ▸ C.algebraMap_mem c
  · rintro z (rfl|⟨j,rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
