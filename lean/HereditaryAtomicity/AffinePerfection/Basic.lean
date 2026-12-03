import Factorization.Hereditary
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Subrings of affine perfections

The affine perfection construction takes the Frobenius roots of an ordinary ring in a fixed
algebraic closure. We use mathlib's embedded `Subalgebra.perfectClosure`; the
subrings under consideration need contain only the prime field. The fraction
field and degree-zero lemmas do not require finite type or hereditary atomicity.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

section Embedded

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (p : ℕ) [ExpChar Ω p] (D : Subring (Subalgebra.perfectClosure A Ω p))

/-- The canonical embedding of the fraction field of an actual subring of the
perfection in the chosen ambient field. -/
def fractionEmbedding : FractionRing D →+* Ω :=
  IsFractionRing.lift (g := (Subalgebra.perfectClosure A Ω p).val.toRingHom.comp D.subtype)
    (Subtype.val_injective.comp Subtype.val_injective)

@[simp]
theorem fractionEmbedding_algebraMap (d : D) :
    fractionEmbedding p D (algebraMap D (FractionRing D) d) = (d.val : Ω) :=
  IsFractionRing.lift_algebraMap _ d

/-- If an ordinary subfield contains the image of the model, every fraction
of the chosen subring belongs to its relative field perfection. -/
theorem fractionEmbedding_range_le_perfectClosure (E : Subfield Ω)
    (hE : (algebraMap A Ω).range ≤ E.toSubring) :
    (fractionEmbedding p D).fieldRange ≤ (perfectClosure E Ω).toSubfield := by
  let f := (Subalgebra.perfectClosure A Ω p).val.toRingHom.comp D.subtype
  have hf : (fractionEmbedding p D).comp (algebraMap D (FractionRing D)) = f :=
    RingHom.ext (fractionEmbedding_algebraMap p D)
  rw [IsFractionRing.ringHom_fieldRange_eq_of_comp_eq hf, Subfield.closure_le]
  rintro _ ⟨d, rfl⟩
  apply (mem_perfectClosure_iff_pow_mem p).mpr
  obtain ⟨n, a, ha⟩ := Subalgebra.mem_perfectClosure_iff.mp d.val.property
  refine ⟨n, ⟨algebraMap A Ω a, hE ⟨a, rfl⟩⟩, ?_⟩
  exact ha

end Embedded

section DegreeZero

variable {R : Type*} [CommRing R] [IsDomain R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

local instance fractionChar : CharP (FractionRing R) p :=
  IsFractionRing.charP_of_isFractionRing R p

local instance fractionAlgebra : Algebra (ZMod p) (FractionRing R) :=
  ZMod.algebra (FractionRing R) p

/-- Every unital subring of a prime-characteristic domain of absolute
transcendence degree zero satisfies ACCP. -/
theorem hereditarilyACCP_of_trdeg_zero
    (h : Algebra.trdeg (ZMod p) (FractionRing R) = 0) :
    Factorization.IsHereditarilyACCP R := by
  have hAlg : Algebra.IsAlgebraic (ZMod p) (FractionRing R) :=
    (trdeg_eq_zero_iff (R := ZMod p) (A := FractionRing R)).mp h
  intro S
  let : CharP S p := S.subtype.charP Subtype.val_injective p
  let := ZMod.algebra S p
  let f : S →+* FractionRing R := (algebraMap R (FractionRing R)).comp S.subtype
  let g : S →ₐ[ZMod p] FractionRing R :=
    { f with commutes' := fun a =>
        RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) S))
          (algebraMap (ZMod p) (FractionRing R))) a }
  let : Algebra.IsIntegral (ZMod p) (FractionRing R) :=
    (Algebra.isAlgebraic_iff_isIntegral (K := ZMod p) (A := FractionRing R)).mp hAlg
  let : Algebra.IsIntegral (ZMod p) S :=
    Algebra.IsIntegral.of_injective g ((IsFractionRing.injective R _).comp Subtype.val_injective)
  let : Field S := (isField_of_isIntegral_of_isField' (S := S) (Field.toIsField (ZMod p))).toField
  infer_instance

end DegreeZero

end HereditaryAtomicity.AffinePerfection
