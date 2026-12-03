import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSeed

/-! # Separating coordinate of the first physical field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p
local notation "C" => AlgebraicClosure k
local notation "F" => RatFunc C
local notation "K" => RatFunc k
local notation "Ω" => AlgebraicClosure F

private local instance movingSeedDecEq : DecidableEq K := Classical.decEq _
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle
attribute [local instance 2000] Algebra.toSMul
private local instance movingSeedConstants : Algebra k Ω := ZMod.algebra _ _
private local instance movingSeedTower : IsScalarTower k K Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)

/-- The first coordinate is the original variable itself, with exponent one. -/
theorem physicalSeed_hasMovingChart : (physicalSeed p).HasMovingChart := by
  let S := physicalSeed p
  have bot : S.fields.arithmetic=⊥ := (physicalSeedWithPole p).property.1
  let e := (IntermediateField.equivOfEq bot).trans (IntermediateField.botEquiv K Ω)
  let j : K ≃ₐ[k] S.fields.arithmetic := e.symm.restrictScalars k
  have hj (a : K) : (j a:Ω)=algebraMap K Ω a := by
    have eq : j a = algebraMap K S.fields.arithmetic a := (e.symm.commutes a).symm
    exact (congrArg (algebraMap S.fields.arithmetic Ω) eq).trans (IsScalarTower.algebraMap_apply K S.fields.arithmetic Ω a).symm
  obtain ⟨chart,coord,val⟩ := MovingPoleChart.of_rational_seed j
    (S.boundary.comap (Subfield.inclusion S.fields.contains)) (fun a => physicalSeed_rational_boundary p _ _ (hj a).symm)
  refine ⟨chart,val,1,by decide,?_⟩
  rw [pow_one,coord,hj,IsScalarTower.algebraMap_apply k[X] K Ω,RatFunc.algebraMap_X]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
