import HereditaryAtomicity.PrimeCounterexample.TwoEndpointMovingPole
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenProjection
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricPolicy

/-! # The geometric successor when the next ordinary round switches endpoints -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedRoundPreparation MixedPrincipalSize MixedDivisorDegree
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} {s i : ℕ}
  (F : FixedSeed p S s) (u : Fin s → S)

local notation "Ω" => ConstantClosure p

/-- Replacing the distinguished coordinate in a fixed affine stage preserves
its geometric data. The dimension of the moving projection gives the
positive pole of the replacement at the very same boundary. -/
theorem reorient (Z : MixedAdaptiveTower.State p S i) (v : F.Witness Z u)
    (e : Z.A) (he : (e : U) ≠ 0)
    (hfinite : Module.Finite (Algebra.adjoin (ZMod p)
      (insert e (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A) :
    let Z' : MixedAdaptiveTower.State p S i := {Z with endpoint := e, nonzero := he}
    Nonempty (F.Witness Z' u) := by
  let Z' : MixedAdaptiveTower.State p S i := {Z with endpoint := e,nonzero := he}
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := F.algebra Z'
  let := F.faithful Z'
  let := F.tower Z'
  let G := MixedCommonImage.Stage Ω Z.A
  let A : F.Affine Z' u := ⟨rfl,v.normal,v.finite,v.flat,v.free,v.separable,v.smooth,hfinite⟩
  let := v.normal
  let := v.finite
  let := v.separable
  let := A.normal
  let := A.finite
  let := A.separable
  obtain ⟨Q,hQ,_⟩ := v.boundary
  let e' := geometricEndpoint Z'
  have hn : e' ≠ 0 := fun h => he (congrArg Subtype.val h)
  have ht := transcendental_of_moving_projection G (F.polynomialMap Z')
    (fun _ _ h => F.injective (congrArg Subtype.val h)) e' (geometricRetained Z' u)
    (A.projection_geometric F Z' u)
  have hsize := positive_size_of_transcendental (d := s) (MixedCommonImage.Stage Ω Z.A) Q hQ e' ht
  exact ⟨⟨A,Q,hQ,(MixedCommonBoundary.positive_pole_iff Q hQ e' hn).mpr hsize⟩⟩

variable [Algebra.FiniteType ℤ S]

/-- A certified preparation at the active endpoint can use the usual
one-endpoint normal open. Its selected successor is a witness for the
opposite colour with the same underlying affine ring. -/
theorem ordinary_successor {Z : State p S i} {job : Option U} (Y : Choice Z u job)
    (v : F.Witness (Z.afterPreparation Y.prepared Y.before Y.finiteBefore) u)
    (marks : Finset (Y.prepared.ring →+* Ω))
    (hR : Y.data.request = FixedSeed.witnessRequest F u v marks Y.data.T)
    (openOK : FixedSeed.certifiesOpen F u v Y.data Y.openPolynomial)
    (hp : Projected (p := p) Z.marked Z.inc u) :
    Nonempty (F.Witness Y.next.toBase u) ∧ Projected (p := p) Y.next.marked Y.next.inc u ∧
      ∃ v' : F.Witness Y.chosen.next u, FixedSeed.balances F u v Y.chosen v' := by
  let := F.algebra (Z.afterPreparation Y.prepared Y.before Y.finiteBefore)
  let := F.faithful (Z.afterPreparation Y.prepared Y.before Y.finiteBefore)
  let := F.tower (Z.afterPreparation Y.prepared Y.before Y.finiteBefore)
  let := v.normal
  let := v.finite
  let := v.separable
  have actual := (v.toAffine.generatorBound F _ u Y.data.T).choose_spec
  have hd := congrArg Requests.generatorBound hR
  have proj := Y.next_projected hp (by
    intro W j hj
    rw [hd]
    exact actual W j hj)
  obtain ⟨v',balance⟩ := FixedSeed.ordinaryGeometry F u hR openOK Y.chosen
  let e := Subring.inclusion Y.chosen.inc (Y.prepared.endpoint (colour (i+1)))
  have he : (e : U) ≠ 0 := (Y.before.keep _).trans_ne (Z.nonzero_at _)
  let := finiteType_of_inclusion Y.next.inc Y.next.finiteA
  let : Algebra.FiniteType (ZMod p) Y.next.A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [Subsingleton.elim ((algebraMap (ZMod p) Y.next.A).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ Y.next.A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have finite (B : Subalgebra (ZMod p) Y.next.A) (h : Algebra.IsIntegral B Y.next.A) :
      Module.Finite B Y.next.A := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨h,Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) B Y.next.A⟩
  have hp' := proj (colour (i+1))
  rw [Y.next.active] at hp'
  exact ⟨reorient F u Y.chosen.next v' e he (finite _ hp'),proj,v',balance⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
