import HereditaryAtomicity.PrimeCounterexample.MixedWitnessPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

/-! # The ordinary one-endpoint geometric induction -/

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

/-- The coordinate sizes are computed in the same two embedded geometric
rings that carry the old and new absolute boundary. -/
def balances (v : F.Witness Z u) {B : Prepared Z u} {H : MvPolynomial (Fin 4) Ω}
    (Y : Selected B H) (v' : F.Witness Y.next u) : Prop := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := v.normal
  let := v.finite
  let := F.algebra Y.next
  let := F.faithful Y.next
  let : Algebra S₀ (MixedCommonImage.Stage Ω Y.A) := F.algebra Y.next
  let : FaithfulSMul S₀ (MixedCommonImage.Stage Ω Y.A) := F.faithful Y.next
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω Y.A) := v'.normal
  let : Module.Finite S₀ (MixedCommonImage.Stage Ω Y.A) := v'.finite
  let t := size (ι := Fin (s+1)) (k := Ω) G (geometricEndpoint Z)
  let f := size (ι := Fin (s+1)) (k := Ω) (MixedCommonImage.Stage Ω Y.A)
  let M : ℝ := (B.weights.m + B.weights.n : ℕ)
  exact M * f (MixedCommonImage.oldMap Ω Y.A Y.y) = B.weights.m * t ∧
    M * f (MixedCommonImage.oldMap Ω Y.A Y.x) = B.weights.n * t

/-- Propagate the fixed affine, unique boundary and moving projection data
for the same selected ring, independently of the choice of its ambient roots. -/
theorem ordinaryGeometry {v : F.Witness Z u} {B : Prepared Z u} {H : MvPolynomial (Fin 4) Ω}
    {marks : Finset (Z.A →+* Ω)} (hR : B.request = witnessRequest F u v marks B.T)
    (hgood : certifiesOpen F u v B H) (Y : Selected B H) :
    ∃ v' : F.Witness Y.next u, balances F u v Y v' := by
  let := F.algebra Z
  let := F.faithful Z
  let : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.flat
  let := v.free
  let := v.separable
  let G' := MixedCommonImage.Stage Ω Y.A
  let : Algebra S₀ G' := F.algebra Y.next
  let : FaithfulSMul S₀ G' := F.faithful Y.next
  let : Algebra (FractionRing S₀) (FractionRing G') := FixedSeed.fractionAlgebra S₀ G'
  let : IsScalarTower Ω S₀ G' := F.tower Y.next
  let inc : G →ₐ[Ω] G' := Subalgebra.inclusion (Algebra.adjoin_mono (R := Ω) Y.inc)
  let := inc.toRingHom.toAlgebra
  let : FaithfulSMul G G' := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun z : G' => (z : U)) he))
  have _tower := IsScalarTower.of_algebraMap_eq (R := S₀) (S := G) (A := G') fun _ => rfl
  let : CharP G p := charP_of_injective_algebraMap (algebraMap Ω G).injective p
  let : CharP L p := IsFractionRing.charP_of_isFractionRing G p
  let q := above P v.boundary.choose
  obtain ⟨had,hb,hn⟩ := hgood
  let norm := hn Y.geometricCubic Y.onOpen
  obtain ⟨η,_,_⟩ := MixedCommonImage.ordinary_equiv_over_old Ω Z.A Y.A _
    (by rintro _ ⟨c,rfl⟩; exact ⟨c.val,rfl⟩) B.modelData Y.geometricCubic (Y.x : U) (Y.y : U)
    Y.generated (fun _ => rfl) q norm Y.split Y.geometric_relation
  let x : G' := MixedCommonImage.oldMap Ω Y.A Y.x
  let y : G' := MixedCommonImage.oldMap Ω Y.A Y.y
  have hx : x*y = algebraMap G G' B.modelData.e := Subtype.ext Y.split
  have heq : x^B.modelData.m+y^B.modelData.n+(B.modelData.tail Y.geometricCubic).aeval y =
      algebraMap G G' (B.modelData.b^B.modelData.N) := by
    let incl : G' →ₐ[G] U := { G'.val.toRingHom with commutes' := fun _ => rfl }
    apply Subtype.ext
    change incl (x^B.modelData.m+y^B.modelData.n+(B.modelData.tail Y.geometricCubic).aeval y) = _
    rw [map_add,map_add,map_pow,map_pow,← Polynomial.aeval_algHom_apply]
    exact Y.geometric_relation
  obtain ⟨hnorm,hfree,hfinite,hfix,hsep,_hdegree,q',huniq,hySize,hxSize,hp,_,_⟩ :=
    MixedCommonBoundary.ordinary_step_in_model (Fact.out : p.Prime) v.boundary.choose
      v.boundary.choose_spec.1 B.modelData had Y.geometricCubic hb norm η x y hx heq
  let := hnorm
  let := hfree
  let := hfinite
  let := hfix
  let := hsep
  let sep : Algebra.IsSeparable (FractionRing S₀) (FractionRing G') := .trans _ L _
  let := v.projection
  have hgen := (Affine.generatorBound F Z u v.toAffine B.T).choose_spec
  let d := (Affine.generatorBound F Z u v.toAffine B.T).choose
  have hd : B.request.generatorBound = d := congrArg Requests.generatorBound hR
  have hm := B.weights.m_large
  have hn := B.weights.generator
  have hpN := B.weights.positive
  have hproj := Y.finite_over_endpoint inferInstance d (by omega) (by omega) hgen
  have hs := (Y.normalized_image q norm).choose_spec.2.2.2
  have hf := Module.Flat.trans S₀ G G'
  have hfr := Module.Free.trans (R := S₀) (S := G) (M := G')
  let := F.algebra Y.next
  let := F.faithful Y.next
  let := F.tower Y.next
  exact ⟨⟨⟨rfl,hnorm,hfix,hf,hfr,sep,hs,hproj⟩,q',huniq,hp⟩,hySize,hxSize⟩

theorem successor {v : F.Witness Z u} {B : Prepared Z u} {H : MvPolynomial (Fin 4) Ω}
    {marks : Finset (Z.A →+* Ω)} (hR : B.request = witnessRequest F u v marks B.T)
    (hgood : certifiesOpen F u v B H) (Y : Selected B H) : Nonempty (F.Witness Y.next u) :=
  ⟨(ordinaryGeometry F u hR hgood Y).choose⟩

variable {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

/-- Each request may include an arbitrary finite set of divisor probes fixed
on the old state. Only the arithmetic point-count estimate enters selection. -/
def geometricPolicy (marks : ∀ j (Z : State p S j), F.Witness Z u → Finset (Z.A →+* Ω)) :
    Policy u a ha (fun _ Z => F.Witness Z u) where
  request j Z v := witnessRequest F u v (marks j Z v)
  ready _ _ v B := ∃ H, H ≠ 0 ∧ certifiesOpen F u v B H
  prepare j Z v := prepare_witness F u a ha v (marks j Z v)
  openEq _ _ _ _ h := ⟨h.choose,h.choose_spec.1⟩
  propagate _ _ _ _ hR _ good Y := (successor F u hR good.choose_spec.2 Y).some

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
