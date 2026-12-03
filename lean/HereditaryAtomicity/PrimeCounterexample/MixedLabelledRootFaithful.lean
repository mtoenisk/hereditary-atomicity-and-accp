import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Faithful flatness of the labelled frame cover

Every prime of the parameter ring has a geometric point above it. Over an
algebraic closure of its residue field, each separable specialized polynomial
has a full numbering of its distinct roots. These choices give a point of the
simultaneous ordered-root chart.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra

open Polynomial

variable {ι R : Type*} [CommRing R] (P : ι → R[X])

/-- Choose all the root frames over an algebraically closed target field. -/
def geometricPoint (L : Type*) [Field L] [IsAlgClosed L] [Algebra R L]
    (hm : ∀ i, (P i).Monic) (hs : ∀ i, ((P i).map (algebraMap R L)).Separable) :
    Chart P →ₐ[R] L := by
  refine (pointsEquivFrames P hm hs (fun _ => IsAlgClosed.splits _)).symm ?_
  intro i
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  classical
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots (hs i)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, (hm i).natDegree_map]

/-- Each parameter prime is the contraction of a prime on the labelled chart. -/
theorem chart_comap_surjective (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (Chart P))) := by
  intro p
  let F := p.asIdeal.ResidueField
  let L := AlgebraicClosure F
  let : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  let f := geometricPoint P L hm (fun i => (hs i).map)
  refine ⟨⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
  apply Ideal.ext
  intro x
  change f (algebraMap R (Chart P) x) = 0 ↔ x ∈ p.asIdeal
  rw [f.commutes]
  change algebraMap F L (algebraMap R F x) = 0 ↔ x ∈ p.asIdeal
  exact (map_eq_zero_iff _ (algebraMap F L).injective).trans p.asIdeal.algebraMap_residueField_eq_zero

/-- The simultaneous labelled chart is faithfully flat over the whole separable locus. -/
theorem chart_faithfullyFlat [Finite ι] (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable) :
    Module.FaithfullyFlat R (Chart P) := by
  have : Algebra.Etale R (Chart P) := chart_etale P hm hs
  exact Module.FaithfullyFlat.of_comap_surjective (chart_comap_surjective P hm hs)

/-- Parameters embed into the simultaneous chart, over an arbitrary parameter ring. -/
theorem chart_algebraMap_injective [Finite ι] (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable) :
    Function.Injective (algebraMap R (Chart P)) := by
  have : Module.FaithfullyFlat R (Chart P) := chart_faithfullyFlat P hm hs
  exact FaithfulSMul.algebraMap_injective R (Chart P)

end HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra
