import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRequests
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState

/-! # Divisor interpolation on the actual fixed-seed geometric states -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedDivisorMarking MixedCommonImage OrdinaryPresentation
open scoped MixedPrimeAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U] [CharP U p]
  [Algebra (ZMod p) U] {S : Subring U} {s i : ℕ} (F : FixedSeed p S s) (Z : State p S i) (u : Fin s → S)

local notation "Ω" => ConstantClosure p
local notation "G" => Stage Ω Z.A
local notation "R" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)
local notation "enum" => seedEnumeration (s+1) (ZMod p)

@[instance_reducible] def ambientSeed (F : FixedSeed p S s) : Algebra R U := F.embedding.toRingHom.toAlgebra

/-- A fixed-seed realization of the geometric carrier with its same underlying ring. -/
def fixedCarrier : let := F.ambientSeed; Subalgebra R U := by
  let := F.ambientSeed
  exact MixedGeometricImage.overSeed (l := Ω) Z.A
    (MixedGeometricImage.seed_mem_of_coordinates Z.A F.embedding (fun j => Z.inc (F.coordinate_mem j)))

def primePolynomialMap : T →+* G :=
  (F.polynomialMap Z).toRingHom.comp (MvPolynomial.map (algebraMap (ZMod p) Ω))

omit [CharP U p] [Algebra (ZMod p) U] in
theorem primePolynomialMap_injective : Function.Injective (F.primePolynomialMap Z) :=
  (show Function.Injective (F.polynomialMap Z) from fun _ _ h => F.injective (congrArg Subtype.val h)).comp
    (MvPolynomial.map_injective _ (algebraMap (ZMod p) Ω).injective)

/-- The requests field on a completed fixed-seed state. Its only inputs are
the current geometric witness and the original endpoint equation. -/
def protectingPoints (v : F.Witness Z u) (z : T) : Finset (Z.A →+* Ω) := by
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := v.finite
  let := Affine.finitePresentation F Z u v.toAffine
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing Ω G
  let : Algebra T G := (F.primePolynomialMap Z).toAlgebra
  let : FaithfulSMul T G := (faithfulSMul_iff_algebraMap_injective ..).mpr (F.primePolynomialMap_injective Z)
  exact divisorRequests Z u (oldMap Ω Z.A) enum z

omit [Algebra (ZMod p) U] in
/-- An actual prepared state with these extra points protects the generic
charts and every codimension-one component of the original endpoint. -/
theorem protectingPoints_spec_of_subset [Algebra.FiniteType ℤ S] (v : F.Witness Z u) (z : T)
    {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (B : Prepared Z u) (hr : F.protectingPoints Z u v z ⊆ B.request.extraPoints)
    (hJ : B.J = baseLabels a ha Z B.request) {H : MvPolynomial (Fin 4) Ω} (Y : Selected B H)
    (C : Type) [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra T C] [FaithfulSMul T C]
    [Algebra C G] [FaithfulSMul C G] [Algebra.IsIntegral C G] [Algebra Y.K C]
    (t : Z.A →+* C) (ht : (algebraMap C G).comp t = oldMap Ω Z.A)
    (hT : ∀ f, algebraMap C G (algebraMap T C f) = F.primePolynomialMap Z f)
    (hK : ∀ c : Y.K, algebraMap C G (algebraMap Y.K C c) = algebraMap Ω G c.val)
    (he : t Z.endpoint ≠ 0) :
    (∀ P ∈ marked C (prependSeed z enum) i, Y.protectedCharts t P.val.asIdeal ∧
      (P.val.asIdeal.map (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n))).IsRadical) ∧
    (z ≠ 0 → IsRadical (algebraMap T C z) →
      IsRadical (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n)
        (algebraMap T C z))) := by
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := v.finite
  let := Affine.finitePresentation F Z u v.toAffine
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing Ω G
  let : Algebra T G := (F.primePolynomialMap Z).toAlgebra
  let : FaithfulSMul T G := (faithfulSMul_iff_algebraMap_injective ..).mpr (F.primePolynomialMap_injective Z)
  let : IsScalarTower T C G := IsScalarTower.of_algebraMap_eq fun f => (hT f).symm
  apply divisorRequests_spec Z u (oldMap Ω Z.A) enum z a ha B _ hJ Y C t ht hK he
  exact hr

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
