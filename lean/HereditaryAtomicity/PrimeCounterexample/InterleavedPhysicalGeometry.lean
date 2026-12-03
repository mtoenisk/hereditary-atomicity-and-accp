import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkNormalization
import HereditaryAtomicity.PrimeCounterexample.SmoothCurve

/-! # Affine normalization of every finite physical arithmetic field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial RatFunc IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
local notation "k" => ZMod p

/-- Smoothness and the affine DVR conditions on the arithmetic normalization
are consequences of the finite field degree, even after purely inseparable steps. -/
theorem physical_normalization_geometry (S : PhysicalStage p C Ω) :
    let K := S.fields.arithmetic
    letI : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
    Module.Finite (ZMod p)[X] (integralClosure (ZMod p)[X] K) ∧ IsFractionRing (integralClosure (ZMod p)[X] K) K ∧
    Algebra.Smooth (ZMod p) (integralClosure (ZMod p)[X] K) ∧ IsDedekindDomain (integralClosure (ZMod p)[X] K) := by
  let K := S.fields.arithmetic
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let N := integralClosure (ZMod p)[X] K
  let : Module.Finite (ZMod p)[X] N := AffinePerfection.finite_integralClosure_of_finite_frobenius
    (K := RatFunc (ZMod p)) p (AffinePerfection.finite_over_frobenius_range (ZMod p) (ZMod p)[X] p)
  let : IsFractionRing N K := IsIntegralClosure.isFractionRing_of_finite_extension (ZMod p)[X] (RatFunc (ZMod p)) K N
  let : Ring.DimensionLEOne N := Ring.DimensionLEOne.of_isIntegral (ZMod p)[X] N
  let j := IsScalarTower.toAlgHom (ZMod p)[X] K Ω
  let F := K.restrictScalars (ZMod p)
  let maps (a : K) : j a∈F := a.property
  let onto (x : Ω) (hx : x∈F) : ∃ a,j a=x := ⟨⟨x,hx⟩,rfl⟩
  let eq := normalizedFieldModel j F maps onto
  let : Algebra.Smooth (ZMod p) (normalizedInField F) := (normalized_geometry_of_finite_arithmetic p j F maps onto).1
  let : Algebra.Smooth (ZMod p) N := Algebra.Smooth.of_equiv eq.symm
  exact ⟨inferInstance,inferInstance,inferInstance,isDedekindDomain_of_smooth_curve (ZMod p) N⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
