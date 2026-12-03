import HereditaryAtomicity.PrimeCounterexample.MixedGeometricPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedSelectedArithmeticImage
import HereditaryAtomicity.PrimeCounterexample.MixedCertifiedHalves

/-! # Retaining the arithmetic tensor-domain in the same geometric policy -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedInfinityNorm MixedDivisorDegree MixedPrincipalSize MixedRoundPreparation IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
  (F : FixedSeed p S s) (u : Fin s → S)
local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω

structure WitnessWithConstants {i : ℕ} (Z : State p S i) extends toGeometry : F.Witness Z u where
  tensor : Z.geometricallyIntegral

variable {i : ℕ} {Z : State p S i}

theorem regularSuccessor (v : F.WitnessWithConstants u Z) {B : Prepared Z u} {H : MvPolynomial (Fin 4) Ω}
    {marks : Finset (Z.A →+* Ω)} (hR : B.request = witnessRequest F u v.toGeometry marks B.T)
    (hgood : certifiesOpen F u v.toGeometry B H) (Y : Selected B H) :
    Nonempty (F.WitnessWithConstants u Y.next) := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing (MixedCommonImage.Stage Ω Z.A)) :=
    FixedSeed.fractionAlgebra S₀ (MixedCommonImage.Stage Ω Z.A)
  let := v.normal
  let := v.finite
  let := v.separable
  let q := above (IsDiscreteValuationRing.maximalIdeal (BoundaryBase (Fin (s+1)) Ω
    (K := FractionRing S₀))) v.boundary.choose
  have good := hgood
  obtain ⟨had,_,hn⟩ := good
  have harith := Y.arithmetic_successor q v.tensor had (hn Y.geometricCubic Y.onOpen)
  exact ⟨⟨(successor F u hR hgood Y).some,harith.1⟩⟩

variable {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

def regularPolicy (marks : ∀ j (Z : State p S j), F.WitnessWithConstants u Z → Finset (Z.A →+* Ω)) :
    Policy u a ha (fun _ Z => F.WitnessWithConstants u Z) where
  request j Z v := witnessRequest F u v.toGeometry (marks j Z v)
  ready _ _ v B := ∃ H, H ≠ 0 ∧ certifiesOpen F u v.toGeometry B H
  prepare j Z v := prepare_witness F u a ha v.toGeometry (marks j Z v)
  openEq _ _ _ _ hv := ⟨hv.choose,hv.choose_spec.1⟩
  propagate _ _ v _ hR _ good Y := (regularSuccessor F u v hR good.choose_spec.2 Y).some

variable {marks : ∀ j (Z : State p S j), F.WitnessWithConstants u Z → Finset (Z.A →+* ConstantClosure p)}

/-- Both normalized coordinate identities on the selected geometric stages
of the stored trajectory. -/
theorem ordinary_size_balance (V : CertifiedRun (F.regularPolicy u a ha marks)) (j : ℕ) :
    balances F u (V.witness j).toGeometry (V.round j).chosen (V.ordinaryWitness j).toGeometry := by
  have hgood : certifiesOpen F u (V.witness j).toGeometry (V.round j).prep (V.round j).H := by
    rw [V.open_eq j]
    exact (V.ready j).choose_spec.2
  obtain ⟨_,h⟩ := ordinaryGeometry F u (V.requested j) hgood (V.round j).chosen
  exact h

/-- The degree fixed for the selected tags before choosing either exponent
bounds their values simultaneously in every ambient valuation. -/
theorem ordinary_tag_bound (V : CertifiedRun (F.regularPolicy u a ha marks)) (j : ℕ) :
    ∀ (W : ValuationSubring U) (n : ℕ), n ∈ (V.round j).prep.T.slots →
      W.valuation ((V.round j).prep.T.a n : U) ≤ max (W.valuation ((V.state j).endpoint : U))
        (MixedProjection.transverseMaximum W.valuation (fun l => (u l : U))) ^
          (V.round j).prep.request.generatorBound := by
  let := F.algebra (V.state j)
  let := F.faithful (V.state j)
  let := F.tower (V.state j)
  rw [congrArg Requests.generatorBound (V.requested j)]
  exact (Affine.generatorBound F (V.state j) u (V.witness j).toAffine (V.round j).prep.T).choose_spec

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
