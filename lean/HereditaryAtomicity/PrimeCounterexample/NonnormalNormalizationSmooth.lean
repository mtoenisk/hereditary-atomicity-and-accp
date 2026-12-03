import HereditaryAtomicity.PrimeCounterexample.NonnormalPureCoordinate
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Jacobson.Ring

/-! # Smoothness of the normalized arithmetic curve after a common-divisor cover -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial

/-- At any closed point of a normal affine curve over a finite field,
a global numerator for its local uniformizer supplies an étale coordinate.
This applies even when the displayed raw equation for the cover is singular. -/
theorem isSmoothAt_of_normal_affine_curve (k B : Type*) [Field k] [Finite k]
    [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (q : Ideal B) [q.IsMaximal] (hq : q≠⊥) : Algebra.IsSmoothAt k q := by
  let V := Localization.AtPrime q
  let : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq V
  obtain ⟨t,ht⟩ := exists_affine_marked_uniformizer q
  have h₀ : t≠0 := fun h => ht.ne_zero (h ▸ map_zero _)
  have htrans : Transcendental k t :=
    fun h => ht.not_isUnit ((h.isIntegral.isUnit h₀).map (algebraMap B V))
  let f : k[X] →ₐ[k] B := aeval t
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k k[X] B := .of_algebraMap_eq' f.comp_algebraMap.symm
  let : Module.IsTorsionFree k[X] B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (transcendental_iff_injective.mp htrans)
  let : Algebra.FiniteType k[X] B := .of_restrictScalars_finiteType k k[X] B
  let : Algebra.FinitePresentation k[X] B := (Algebra.FinitePresentation.of_finiteType (R := k[X]) (A := B)).mp inferInstance
  let P := q.under k[X]
  let := Localization.AtPrime.algebraOfLiesOver P q
  let : Field (B ⧸ q) := Ideal.Quotient.field q
  let : Module.Finite k (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ q)
  let : Finite (B ⧸ q) := Module.finite_of_finite k
  let : Finite P.ResidueField := Finite.of_injective (algebraMap P.ResidueField q.ResidueField)
    (algebraMap P.ResidueField q.ResidueField).injective
  have hX : X ∈ P := by
    change aeval t X ∈ q
    rw [aeval_X]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V q t).mp ht.not_isUnit
  let : Algebra.IsUnramifiedAt k[X] q := (Algebra.isUnramifiedAt_iff_map_eq k[X] P q).mpr
    ⟨inferInstance,by
      apply le_antisymm
      · rw [IsScalarTower.algebraMap_eq k[X] B V,← Ideal.map_map,← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)
      · rw [ht.irreducible.maximalIdeal_eq,Ideal.span_singleton_le_iff_mem]
        have h := Ideal.mem_map_of_mem (algebraMap k[X] V) hX
        rw [IsScalarTower.algebraMap_apply k[X] B V] at h
        change algebraMap B V (aeval t X) ∈ _ at h
        rwa [aeval_X] at h⟩
  let : Algebra.IsEtaleAt k[X] q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  exact Algebra.FormallySmooth.comp k k[X] V

/-- The affine normalization again supplies the smooth input for the
next ordinary step, including after a partially normalized cover. -/
theorem smooth_normal_affine_curve (k B : Type*) [Field k] [Finite k]
    [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (hB : ¬IsField B) : Algebra.Smooth k B := by
  let : Algebra.FinitePresentation k B := (Algebra.FinitePresentation.of_finiteType (R := k) (A := B)).mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x => ?_),inferInstance⟩
  obtain ⟨q,hq,hx⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  exact ((PrimeSpectrum.le_iff_specializes x ⟨q,hq.isPrime⟩).mp hx).mem_open
    Algebra.isOpen_smoothLocus (isSmoothAt_of_normal_affine_curve k B q (Ring.ne_bot_of_isMaximal_of_not_isField hq hB))

end HereditaryAtomicity.PrimeCounterexample
