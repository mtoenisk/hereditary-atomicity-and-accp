import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedAllRanksPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRealization

/-! # Choosing the geometric open for one-endpoint ordinary steps -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedInfinityNorm MixedDivisorDegree MixedPrincipalSize MixedRoundPreparation IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra Polynomial WithZero nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S] {s i : ℕ}
  (F : FixedSeed p S s) (u : Fin s → S) {Z : State p S i}

local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω
local notation "G" => MixedCommonImage.Stage Ω Z.A
local notation "L" => FractionRing G
local notation "P" => IsDiscreteValuationRing.maximalIdeal (BoundaryBase (Fin (s+1)) Ω (K := FractionRing S₀))

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

def witnessRequest (v : F.Witness Z u) (marks : Finset (Z.A →+* Ω)) (T : Tags Z.A) : Requests Z := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.separable
  exact ⟨(Affine.generatorBound F Z u v.toAffine T).choose,
    (boundaryPole G v.boundary.choose (geometricEndpoint Z)).natAbs,0,marks⟩

def certifiesOpen (v : F.Witness Z u) (B : Prepared Z u) (H : MvPolynomial (Fin 4) Ω) : Prop := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := v.normal
  let := v.finite
  let := v.separable
  let q := above P v.boundary.choose
  exact B.modelData.Admissible p ∧ B.modelData.Boundary (k := Ω) (K := L) q ∧
    ∀ c, MvPolynomial.eval c H ≠ 0 → B.modelData.NormalStep (K := L) q c

theorem prepare_witness {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (v : F.Witness Z u) (marks : Finset (Z.A →+* Ω)) :
    ∃ B : Prepared Z u, B.request = witnessRequest F u v marks B.T ∧ B.J = baseLabels a ha Z B.request ∧
      ∃ H : MvPolynomial (Fin 4) Ω, H ≠ 0 ∧ certifiesOpen F u v B H := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.flat
  let := v.free
  let := v.separable
  let := Affine.finitePresentation F Z u v.toAffine
  let : CharP G p := charP_of_injective_algebraMap (algebraMap Ω G).injective p
  let : CharP L p := IsFractionRing.charP_of_isFractionRing G p
  let q := above P v.boundary.choose
  obtain ⟨B,hR,hJ,ha',hv,H,hn,hH⟩ := prepare_geometric_all_ranks (R := S₀) (K := L) Z u a ha
    (witnessRequest F u v marks) q v.boundary.choose_spec.2 v.smooth
    (F.polynomialMap Z) (fun _ _ he => F.injective (congrArg Subtype.val he))
    (Affine.projection_geometric F Z u v.toAffine)
  exact ⟨B,hR,hJ,H,hn,ha',hv,hH⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
