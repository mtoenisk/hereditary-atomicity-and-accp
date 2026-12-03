import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # Algebraically closed constants on the generic vertical line

Inside a normal overfield of a rational function field, the compositum with
the algebraic constants is normal over the original rational function field.
Its rational parameter remains transcendental, and identifies the compositum
with the one-variable field over the enlarged constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedGeometricConstants

open IntermediateField Polynomial
open scoped IntermediateField algebraAdjoinAdjoin

variable (k F Ω : Type*) [Field k] [Field F] [Field Ω]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]

/-- Constants in the ambient algebraic closure of the generic family. -/
abbrev Constants := algebraicClosure k Ω

/-- Adjoin all algebraic constants to the original parameter field. -/
abbrev Compositum := adjoin F (algebraicClosure k Ω : Set Ω)

/-- Normality is valid also when k is not perfect. Every automorphism of the
parameter field's normal overfield preserves the elements algebraic over k. -/
theorem normal_compositum [Normal F Ω] : Normal F (Compositum k F Ω) := by
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rw [Compositum, adjoin_map]
  apply adjoin.mono
  rintro _ ⟨x,hx,rfl⟩
  exact (map_mem_algebraicClosure_iff (σ.toAlgHom.restrictScalars k)).mpr hx

variable {k F Ω} (t : F)

/-- The rational parameter stays transcendental over all algebraic constants. -/
theorem transcendental_over_constants (ht : Transcendental k t) :
    Transcendental (Constants k Ω) (algebraMap F Ω t) := by
  apply (Algebra.IsAlgebraic.transcendental_iff k (Constants k Ω)).mp
  intro h
  exact ht ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F Ω) (algebraMap F Ω).injective).mp h)

/-- Generating the vertical field by the transcendental parameter over its
enlarged constants gives the same underlying subfield of the ambient field. -/
theorem adjoin_parameter_eq_compositum (htop : adjoin k {t} = ⊤) :
    (adjoin (Constants k Ω) {algebraMap F Ω t}).toSubfield = (Compositum k F Ω).toSubfield := by
  let C := Constants k Ω
  let x := algebraMap F Ω t
  let j := IsScalarTower.toAlgHom k F Ω
  have hF : adjoin k {x} = j.fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← htop, adjoin_map, Set.image_singleton]
    rfl
  apply SetLike.ext'
  apply Set.Subset.antisymm
  · apply (adjoin_subset_adjoin_iff C).mpr
    constructor
    · rintro _ ⟨c,rfl⟩
      exact subset_adjoin F _ c.property
    · apply Set.singleton_subset_iff.mpr
      exact (Compositum k F Ω).algebraMap_mem t
  · apply (adjoin_subset_adjoin_iff F).mpr
    constructor
    · change (j.fieldRange : Set Ω) ⊆ adjoin C {x}
      rw [← hF]
      apply (adjoin_subset_adjoin_iff k).mpr
      constructor
      · rintro _ ⟨c,rfl⟩
        rw [IsScalarTower.algebraMap_apply k C Ω]
        exact (adjoin C {x}).algebraMap_mem _
      · exact subset_adjoin _ _
    · intro a ha
      exact (adjoin C {x}).algebraMap_mem (⟨a,ha⟩ : C)

/-- The parameter field with algebraically closed constants as an actual
subfield of the joint normal overfield. -/
def rationalCompositumEquiv (ht : Transcendental k t) (htop : adjoin k {t} = ⊤) :
    RatFunc (Constants k Ω) ≃+* Compositum k F Ω :=
  (RatFunc.algEquivOfTranscendental (algebraMap F Ω t)
    (transcendental_over_constants t ht)).toRingEquiv.trans
      (RingEquiv.subfieldCongr (adjoin_parameter_eq_compositum t htop))

theorem rationalCompositumEquiv_X (ht : Transcendental k t) (htop : adjoin k {t} = ⊤) :
    ((rationalCompositumEquiv (Ω := Ω) t ht htop RatFunc.X : Compositum k F Ω) : Ω) =
      algebraMap F Ω t :=
  RatFunc.algEquivOfTranscendental_X _ _

theorem rationalCompositumEquiv_constant (ht : Transcendental k t) (htop : adjoin k {t} = ⊤)
    (c : Constants k Ω) :
    ((rationalCompositumEquiv t ht htop (algebraMap (Constants k Ω) _ c) :
      Compositum k F Ω) : Ω) = c :=
  congrArg Subtype.val ((RatFunc.algEquivOfTranscendental (algebraMap F Ω t)
    (transcendental_over_constants t ht)).commutes c)

end HereditaryAtomicity.PrimeCounterexample.MixedGeometricConstants
