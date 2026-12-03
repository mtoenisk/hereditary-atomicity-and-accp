import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedOrdinaryDivisors
import HereditaryAtomicity.PrimeCounterexample.MixedRoundDivisorProperties

/-! # Ordinary round estimates in the fixed polynomial-seed subrings -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedDivisorMarking MixedPrincipalSize MixedCommonImage
open scoped MixedPrimeAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S] {s i : ℕ}
    (F : FixedSeed p S s) (Z : State p S i) (u : Fin s → S)
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)
local notation "G" => Stage Ω Z.A
local notation "sz" => size (ι := Fin (s+1)) (k := Ω)

variable {B : Prepared Z u} {H : MvPolynomial (Fin 4) (ConstantClosure p)}
    (v : F.Witness Z u) (z : (Seed (Fin (s+1)) (ZMod p))) (Y : Selected B H) (v' : F.Witness Y.next u)

omit [Algebra (ZMod p) U] [Algebra.FiniteType ℤ S] in
/-- The fixed-seed signed-divisor estimate applies to the old and ordinary
carriers used by the absolute half tower, with the endpoint gap given by its
absolute size. -/
theorem round_of_ordinary_factors
    (factor : boundedOrdinaryFactors F Z u v z Y v') :
    let := F.ambientSeed
    let := F.algebra Z
    let := F.faithful Z
    let := v.normal
    let := v.finite
    let := F.algebra Y.next
    let := F.faithful Y.next
    let nextNormal := v'.normal
    let nextFinite := v'.finite
    let : Algebra R (Stage Ω Y.A) := F.algebra Y.next
    let : FaithfulSMul R (Stage Ω Y.A) := F.faithful Y.next
    let : IsIntegrallyClosed (Stage Ω Y.A) := nextNormal
    let : Module.Finite R (Stage Ω Y.A) := nextFinite
    1 ≤ sz (Stage Ω Y.A) (oldMap Ω Y.A Y.x) →
    Run.OrdinaryDivisorRound (F.fixedCarrier Z) (F.fixedCarrier Y.next) (Y.y : U)
      (prependSeed z (seedEnumeration (s+1) (ZMod p))) i B.weights.m B.weights.n
      (sz G (geometricEndpoint Z)) := by
  let := F.ambientSeed
  let A := F.fixedCarrier Z
  dsimp only
  intro hx h _ ac tower _ _ _ _ _ _ _
  have hAlg : ac = (F.primePolynomialMap Z).toAlgebra := Algebra.algebra_ext _ _ fun r => by
    change algebraMap T A r = F.primePolynomialMap Z r
    rw [IsScalarTower.algebraMap_apply T R A]
    rfl
  subst ac
  obtain ⟨hmark,_,hd⟩ := factor
  refine ⟨hmark,?_⟩
  intro f g r hf hg hs hM hE supp
  exact hd f g r hf hg (hs.trans_le hx) hM hE supp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
