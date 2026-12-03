import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPhysical
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSeed

/-! # Arithmetic boundary on the literal seeded physical field -/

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

private local instance physicalNormSeedDecEq : DecidableEq K := Classical.decEq _
attribute [local instance 2000] Algebra.toSMul
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle
private local instance physicalNormSeedConstants : Algebra k Ω := ZMod.algebra _ _
private local instance physicalNormSeedConstantTower : IsScalarTower k K Ω :=
  .of_algebraMap_eq' (Subsingleton.elim _ _)

/-- On the actual rational stage the arithmetic boundary is normalized
by eight times the degree in the original seed coordinate. -/
theorem physicalSeed_arithmeticBoundary : (physicalSeed p).ArithmeticBoundary := by
  let S := physicalSeed p
  have bot : S.fields.arithmetic=⊥ := (physicalSeedWithPole p).property.1
  let e := (IntermediateField.equivOfEq bot).trans (IntermediateField.botEquiv K Ω)
  have em (a : S.fields.arithmetic) : algebraMap K Ω (e a)=(a:Ω) := by
    have h : algebraMap K S.fields.arithmetic (e a)=a := e.injective (e.commutes _)
    exact (IsScalarTower.algebraMap_apply K S.fields.arithmetic Ω (e a)).trans
      (congrArg (algebraMap S.fields.arithmetic Ω) h)
  have hv (a : S.fields.arithmetic) : S.arithmeticValuation a=RatFunc.inftyValuation k (e a) :=
    physicalSeed_rational_boundary p a (e a) (em a)
  obtain ⟨norm,res⟩ := rationalSeed_transport S.arithmeticValuation e hv
  have dim : Module.finrank K S.fields.arithmetic=1 :=
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  refine ⟨norm,res,?_⟩
  change S.scale=8/(Module.finrank K S.fields.arithmetic : ℚ)
  rw [dim,Nat.cast_one,div_one]
  exact (physicalSeed_pole p).1

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
