import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalNormalImages
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkNormalization

/-! # Geometric points of the arithmetic normalization of a physical stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
attribute [local instance] Polynomial.algebra
variable (S : PhysicalStage p C Ω)
local notation "AS" => PhysicalNormalImage S.fields.arithmetic
local notation "GS" => PhysicalNormalImage S.fields.geometric

theorem PhysicalStage.arithmeticNormal_le_geometric [IsScalarTower (ZMod p)[X] C[X] Ω] : (AS).toSubring ≤ (GS).toSubring :=
  physicalNormal_constant_le _ _ S.fields.contains

theorem PhysicalStage.normalImages_integral [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω] :
    (Subring.inclusion S.arithmeticNormal_le_geometric).IsIntegral :=
  physicalNormal_constant_integral _ _ S.fields.contains

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
theorem PhysicalStage.raw_le_arithmeticNormal : S.order ≤ AS := by
  rintro _ ⟨b,hb,rfl⟩
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  exact ⟨b,(Algebra.IsIntegral.isIntegral (⟨b,hb⟩ : S.raw)).map S.raw.val,rfl⟩

def PhysicalStage.normalElement (S : PhysicalStage p C Ω) (a : S.raw) :
    PhysicalNormalImage S.fields.arithmetic := ⟨_,S.raw_le_arithmeticNormal ⟨_,a.property,rfl⟩⟩

section Points
variable [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- The actual ring image used at every numbered stage is Dedekind. -/
theorem PhysicalStage.normalImage_dedekind (S : PhysicalStage p C Ω) :
    IsDedekindDomain (PhysicalNormalImage S.fields.arithmetic).toSubring := by
  let K := S.fields.arithmetic
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let j := IsScalarTower.toAlgHom (ZMod p)[X] K Ω
  rw [physicalNormal_eq_normalized]
  exact (normalized_geometry_of_finite_arithmetic p j (K.restrictScalars (ZMod p))
    (fun a => a.property) (fun a ha => ⟨⟨a,ha⟩,rfl⟩)).2

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
/-- Every old prime used by the tuple assembly has an actual geometric
representative because the stage normalization is finite over the seed. -/
theorem PhysicalStage.normalImage_point {κ : Type*} [Field κ] [Algebra (ZMod p) κ] [IsAlgClosed κ]
    (S : PhysicalStage p C Ω) [IsDedekindDomain (PhysicalNormalImage S.fields.arithmetic).toSubring]
    (v : IsDedekindDomain.HeightOneSpectrum (PhysicalNormalImage S.fields.arithmetic).toSubring) :
    ∃ P : SheetPoint (PhysicalNormalImage S.fields.arithmetic).toSubring κ, P.place=v := by
  let K := S.fields.arithmetic
  let A := PhysicalNormalImage K
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : Module.Finite (ZMod p)[X] (integralClosure (ZMod p)[X] K) :=
    AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc (ZMod p)) p
      (AffinePerfection.finite_over_frobenius_range (ZMod p) (ZMod p)[X] p)
  let : Module.Finite (ZMod p)[X] A := Module.Finite.equiv (physicalNormalEquiv K).toLinearEquiv
  let : Algebra (ZMod p) A := ((algebraMap (ZMod p)[X] A).comp (algebraMap (ZMod p) (ZMod p)[X])).toAlgebra
  let : SMul (ZMod p) A := (inferInstance : Algebra (ZMod p) A).toSMul
  let : IsScalarTower (ZMod p) (ZMod p)[X] A := .of_algebraMap_eq fun _ => rfl
  let : Algebra.FiniteType (ZMod p) A := Algebra.FiniteType.trans (S := (ZMod p)[X]) inferInstance inferInstance
  exact SheetPoint.of_heightOne (k := (ZMod p)) (B := A) v
end Points


variable {T U : PhysicalStage p C Ω}
local notation "NT" => PhysicalNormalImage T.fields.arithmetic
local notation "NU" => PhysicalNormalImage U.fields.arithmetic

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- A finite batch extension includes the full affine normalizations
integrally, even if its raw orders differ from their normalizations. -/
theorem BatchExtension.affineNormal_le (f : BatchExtension T U) : (NT).toSubring ≤ (NU).toSubring := fun _ h =>
  (mem_physicalNormal _).mpr ⟨f.arithmetic ((mem_physicalNormal _).mp h).1,((mem_physicalNormal _).mp h).2⟩

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
theorem BatchExtension.affineNormal_integral (f : BatchExtension T U) :
    (Subring.inclusion f.affineNormal_le).IsIntegral :=
  integral_raw_to_union NT (NU).toSubring _ fun b => ((mem_physicalNormal _).mp b.property).2

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
