import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSeed

/-! # The arithmetic and geometric scalar maps in the fixed algebraic closure -/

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

private local instance : DecidableEq F := Classical.decEq _
private local instance : DecidableEq K := Classical.decEq _
attribute [local instance 2000] Algebra.toSMul
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle

local instance arithmeticConstants : Algebra k Ω := ZMod.algebra _ _
local instance geometricConstants : Algebra C Ω := ((algebraMap F Ω).comp (algebraMap C F)).toAlgebra
local instance arithmeticTriangle : IsScalarTower k k[X] Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)
local instance arithmeticRationalTriangle : IsScalarTower k K Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)
local instance geometricRationalTriangle : IsScalarTower C F Ω := .of_algebraMap_eq fun _ => rfl
local instance geometricTriangle : IsScalarTower C C[X] Ω := .of_algebraMap_eq fun a => by
  apply congrArg (algebraMap F Ω)
  exact IsScalarTower.algebraMap_apply C C[X] F a

local instance seedGeometricTriangle : IsScalarTower k[X] C[X] Ω := .of_algebraMap_eq fun a => by
  apply congrArg (algebraMap F Ω)
  let φ := mapRingHom (algebraMap k C)
  have hj := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ
    (Polynomial.map_injective _ (algebraMap k C).injective)
  change RatFunc.map φ hj (algebraMap k[X] K a)=algebraMap C[X] F (φ a)
  simpa only [map_one,div_one] using RatFunc.map_apply_div φ hj a 1

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
