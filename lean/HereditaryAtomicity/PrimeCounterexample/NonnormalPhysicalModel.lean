import HereditaryAtomicity.PrimeCounterexample.NonnormalRealizedRow
import HereditaryAtomicity.PrimeCounterexample.NonnormalFieldExtension
import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFields
import HereditaryAtomicity.CharP.FunctionField

/-! # Paired physical affine stages in the common closure -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

/-- The canonical embeddings of all field stages respect their original
polynomial seed even after the field parameter changes. -/
scoped instance physicalPolynomialTower {a Ω : Type*} [Field a] [Field Ω] [Algebra a[X] Ω]
    [Algebra (RatFunc a) Ω] [IsScalarTower a[X] (RatFunc a) Ω]
    (K : IntermediateField (RatFunc a) Ω) : IsScalarTower a[X] K Ω :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply a[X] (RatFunc a) K,
      ← IsScalarTower.algebraMap_apply (RatFunc a) K Ω,
      ← IsScalarTower.algebraMap_apply a[X] (RatFunc a) Ω]

variable (p : ℕ) [Fact p.Prime]
variable (C Ω : Type*) [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

/-- A single affine model shared by every request of an ordinary round.
Both fields and the inclusion between them live in the fixed closure.
The raw ring can be singular away from the seed fibre. -/
structure PhysicalStage where
  fields : EmbeddedFieldPair (RatFunc (ZMod p)) (RatFunc C) Ω
  finiteArithmetic : FiniteDimensional (RatFunc (ZMod p)) fields.arithmetic
  finiteGeometric : FiniteDimensional (RatFunc C) fields.geometric
  raw : Subalgebra (ZMod p)[X] fields.arithmetic
  finiteRaw : Module.Finite (ZMod p)[X] raw
  fractionRaw : IsFractionRing raw fields.arithmetic
  markedNormal : ∀ M : MaximalSpectrum raw,algebraMap (ZMod p)[X] raw X ∈ M.asIdeal →
    IsIntegrallyClosed (LocalSubring.ofPrime raw.toSubring M.asIdeal).toSubring
  boundary : Valuation fields.geometric ℤᵐ⁰
  surjective : Function.Surjective boundary
  arithmeticSurjective : Function.Surjective (boundary.comap (Subfield.inclusion fields.contains))
  nonnegative : ∀ b : fields.geometric,IsIntegral (ZMod p)[X] (b:Ω) → 0≤(boundary b).log
  scale : ℚ
  scale_pos : 0<scale

variable {p C Ω}

scoped instance physicalRawChar [CharP Ω p] (S : PhysicalStage p C Ω) : CharP S.raw p :=
  ((algebraMap S.fields.arithmetic Ω).comp S.raw.val.toRingHom).charP
    ((algebraMap S.fields.arithmetic Ω).injective.comp Subtype.val_injective) p

noncomputable scoped instance physicalRawConstants [CharP Ω p] (S : PhysicalStage p C Ω) : Algebra (ZMod p) S.raw :=
  ZMod.algebra _ _

/-- The actual affine image of the raw stage in the common closure. -/
noncomputable def PhysicalStage.order (S : PhysicalStage p C Ω) : Subalgebra (ZMod p)[X] Ω :=
  S.raw.map (IsScalarTower.toAlgHom (ZMod p)[X] S.fields.arithmetic Ω)

attribute [local instance] Polynomial.algebra

/-- A geometric normalization stage inherits the arithmetic integral pole
test even over the infinite algebraic closure of the constants. -/
theorem geometric_normalization_nonnegative [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    (S : PhysicalStage p C Ω) (b : integralClosure C[X] S.fields.geometric) :
    0≤(S.boundary b).log := by
  apply S.nonnegative
  exact isIntegral_trans (R := (ZMod p)[X]) _ (b.property.map (IsScalarTower.toAlgHom C[X] S.fields.geometric Ω))

/-- The inclusions and normalized valuations needed to carry every
earlier request through the rest of a finite batch. -/
structure BatchExtension (S T : PhysicalStage p C Ω) where
  arithmetic : S.fields.arithmetic.toSubfield≤T.fields.arithmetic.toSubfield
  geometric : S.fields.geometric.toSubfield≤T.fields.geometric.toSubfield
  raw : S.order≤T.order
  separable : letI := (Subfield.inclusion geometric).toAlgebra
    Algebra.IsSeparable S.fields.geometric T.fields.geometric
  size : ∀ (a : S.fields.geometric) (b : T.fields.geometric), (a:Ω)=(b:Ω) →
    T.scale*(T.boundary b).log=S.scale*(S.boundary a).log

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
