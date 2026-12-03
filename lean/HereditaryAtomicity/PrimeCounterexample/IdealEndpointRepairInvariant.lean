import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalChartRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedGeometricRound
import HereditaryAtomicity.PrimeCounterexample.MixedCommonBalancedBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedRefinedProjection

/-! # The geometric marked invariant after an arithmetic balanced repair -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open IdealEndpointGluing MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree MixedCommonImage
  MixedBalanced CharTwoCounterexample BalancedCover MixedRoundPreparation
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance 2100] FixedSeed.fractionAlgebra



variable {p ℓ s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} {Z : Stage p S ℓ i}
    {u : Fin s → S} {I : Ideal S} {ι : Type} [Finite ι] [Nonempty ι]
local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "R₀" => Seed ι Ω₀
local notation "K₁" => FractionRing G
local notation "tG" => oldMap Ω₀ Z.base.A
variable [Algebra (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
  [FaithfulSMul (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
variable (v : Z.Geometry u I ι) (hℓ : 0 < ℓ) (P : Refinement Z.base)
local notation "N" => MixedCommonImage.Stage Ω₀ P.ring
variable [Algebra (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) P.ring)]
  [FaithfulSMul (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) P.ring)]

private local instance : Algebra R₀ (MixedCommonImage.Stage Ω₀ (Z.after hℓ P).base.A) :=
  inferInstanceAs (Algebra R₀ N)
private local instance : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ (Z.after hℓ P).base.A) :=
  inferInstanceAs (FaithfulSMul R₀ N)


omit [Algebra (ZMod p) U] in
private theorem projection_after [Algebra.FiniteType ℤ S] (prior : MixedAdaptiveTower.Run.EndpointProjection Z.base u) :
    MixedAdaptiveTower.Run.EndpointProjection P.enlarge u := by
  let D := Algebra.adjoin (ZMod p) (insert Z.base.endpoint (Set.range (Subring.inclusion Z.base.inc ∘ u)))
  let : Algebra.FiniteType ℤ Z.base.A := finiteType_of_inclusion Z.base.inc Z.base.finiteA
  let : Algebra.FiniteType (ZMod p) Z.base.A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [Subsingleton.elim ((algebraMap (ZMod p) Z.base.A).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ Z.base.A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have finiteD : Module.Finite D Z.base.A := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨prior,Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) D Z.base.A⟩
  let e : P.ring := Subring.inclusion P.inc Z.base.endpoint
  let us : Fin s → P.ring := Subring.inclusion (Z.base.inc.trans P.inc) ∘ u
  let proj : Subalgebra (ZMod p) P.ring := Algebra.adjoin (ZMod p) (insert e (Set.range us))
  let : Module.Finite proj P.ring := P.finite_over_endpoint u finiteD
  exact inferInstanceAs (Algebra.IsIntegral proj P.ring)

include v in
omit [Algebra (ZMod p) U] [Finite ι] in
set_option maxHeartbeats 3000000 in
/-- Carry the fixed seed ideal and the evolving one through the same finite
étale repair that serves an arithmetic job. All old affine floors are available
on the actual embedded output, as is the full height-one size cutoff. -/
theorem Stage.Geometry.after_repair [Algebra.FiniteType ℤ S] (a : Z.base.A) (L : ℕ)
    (tower : letI := finalChartAlgebra Ω₀ P.inc; IsScalarTower R₀ G N)
    (geometric : P.enlarge.geometricallyIntegral)
    (step : letI := v.normal; letI := v.finite; letI := v.separable
      NormalStep (ι := ι) (k := Ω₀) G (tG a) p L)
    (model : letI := finalChartAlgebra Ω₀ P.inc
      FactorCover.Ring (tG a) (p*L-smallExponent p L) (smallExponent p L) ≃ₐ[G] N) :
    Nonempty ((Z.after hℓ P).Geometry u I ι) := by
  let := v.normal
  let := v.finite
  let := v.flat
  let := v.separable
  let := finalChartAlgebra Ω₀ P.inc
  let := tower
  have : FaithfulSMul G N := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun z : N => (z : U)) he))
  let towerΩ : IsScalarTower Ω₀ G N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨normal,free,finite,finiteS,sep,_,⟨T,hT,retained⟩,_,_⟩ :=
    MixedCommonBoundary.balanced_in_model v.boundary.choose v.boundary.choose_spec.1 (tG a) step model
  let := normal
  let := free
  let := finite
  let := finiteS
  let := sep
  let : Module.Flat R₀ N := Module.Flat.trans R₀ G N
  let etale := step.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let : Algebra.Etale G N := Algebra.Etale.of_equiv model
  have smooth := smooth_height_one_of_etale (k := Ω₀) (A := G) (C := N) v.smooth
  have hred (J : Ideal Z.base.A) (hj : (J.map tG).IsRadical) :
      ((J.map (Subring.inclusion P.inc)).map (oldMap Ω₀ P.ring)).IsRadical := by
    have h := IdealEndpointUnion.map_isRadical_of_finite_projective_etale (B := N) (J.map tG) hj
    rw [Ideal.map_map] at h ⊢
    exact h
  have fixed : (Z.after hℓ P).fixedIdeal I = (Z.fixedIdeal I).map (Subring.inclusion P.inc) :=
    (Ideal.map_map (I := I) (Subring.inclusion Z.base.inc) (Subring.inclusion P.inc)).symm
  have fixedRad : (((Z.after hℓ P).fixedIdeal I).map (oldMap Ω₀ P.ring)).IsRadical := by
    rw [fixed]
    exact hred _ v.fixed
  have residualRad := hred _ v.residual
  let z := v.markedPrefix.choose
  have hpre := v.markedPrefix.choose_spec.2
  have nz := (map_ne_zero_iff _ (Subring.inclusion_injective P.inc)).mpr v.markedPrefix.choose_spec.1
  have pref := Z.fixedIdeal_prefix_after hℓ P I hpre
  have hpole := retained (tG Z.base.endpoint) v.boundary.choose_spec.2
  refine ⟨⟨normal,finiteS,inferInstanceAs (Module.Flat R₀ N),
    Algebra.IsSeparable.trans (FractionRing R₀) K₁ (FractionRing N),smooth,
    geometric,projection_after P v.projection,fixedRad,residualRad,
    ⟨Subring.inclusion P.inc z,nz,pref⟩,T,hT,?_⟩⟩
  exact hpole

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
