import HereditaryAtomicity.AffinePerfection.FiniteChartHeights
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Generic dimension of the differential module

A finitely generated field extension of a perfect field has a separating
transcendence basis. The polynomial algebra on that basis has one independent
differential per generator. The differentials base change through its fraction
field and the remaining separable algebraic extension.
-/

open Module
open scoped IntermediateField.algebraAdjoinAdjoin TensorProduct

namespace HereditaryAtomicity.AffinePerfection

/-- The dimension of the Kähler differentials of a finitely generated
extension of a perfect field is its transcendence degree. -/
theorem finrank_field_differentials_eq_trdeg
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    finrank K Ω[K⁄k] = (Algebra.trdeg k K).toNat := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let v := ((↑) : s → K)
  let A := Algebra.adjoin k (Set.range v)
  let F := IntermediateField.adjoin k (Set.range v)
  let : Algebra.IsSeparable F K := by
    change Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → K))) K
    convert! hsep <;> simp
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let : Algebra.FormallyEtale A K := Algebra.FormallyEtale.comp A F K
  let : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card s) k (MvPolynomial s k) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k s
  let : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card s) k A :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (Nat.card s) hs.1.aevalEquiv
  let : Algebra.IsStandardSmooth k A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (Nat.card s)
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := A) (Nat.card s)
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A K).finrank_eq,
    Module.finrank_baseChange, Module.finrank, hr, ← hs.cardinalMk_eq_trdeg]
  simp

/-- The generic fiber of the differentials of the actual affine algebra has
dimension equal to the transcendence degree of its function field. -/
theorem finrank_generic_differentials_eq_trdeg {k A K : Type*}
    [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    finrank K (K ⊗[A] Ω[A⁄k]) = (Algebra.trdeg k K).toNat := by
  let : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  let : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  let : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A K).finrank_eq.trans
    (finrank_field_differentials_eq_trdeg k K)

/-- On a regular rational stalk of an integral affine algebra, the marked
tangent dimension is the transcendence degree of its function field. -/
theorem finrank_regular_point_tangent_eq_trdeg {k A : Type*} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (x : A →ₐ[k] k) [IsRegularLocalRing (affinePointLocalRing x)] :
    finrank k (Dual k (RingHom.ker x.toRingHom).Cotangent) =
      (Algebra.trdeg k (FractionRing A)).toNat := by
  let : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  have h := ringKrullDim_affinePointLocalRing_eq_tangent x
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker x.toRingHom) (affinePointLocalRing x),
    rationalPoint_height_eq_functionField_trdeg x] at h
  exact_mod_cast h.symm

/-- The cotangent fiber and the generic differential module of an integral
affine variety have the same dimension at a regular rational point. -/
theorem finrank_generic_differentials_eq_regular_tangent {k A : Type*} [Field k] [PerfectField k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (x : A →ₐ[k] k) [IsRegularLocalRing (affinePointLocalRing x)] :
    finrank (FractionRing A) ((FractionRing A) ⊗[A] Ω[A⁄k]) =
      finrank k (Dual k (RingHom.ker x.toRingHom).Cotangent) :=
  finrank_generic_differentials_eq_trdeg.trans (finrank_regular_point_tangent_eq_trdeg x).symm

end HereditaryAtomicity.AffinePerfection
