import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRequests
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricDivisorDescent
import HereditaryAtomicity.PrimeCounterexample.MixedWitnessPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedCommonOrdinaryModel

/-! # Divisor descent in the ordinary subring selected by the geometric policy -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open CharTwoCounterexample.SmallDivisorDescent IsDedekindDomain OrdinaryPresentation MixedCommonImage MixedDivisorDegree MixedPrincipalSize MixedInfinityNorm
open MixedDivisorMarking MixedAffineFormula MixedZeroOrders AffinePerfection
open scoped MixedPrimeAlgebra Polynomial WithZero
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- The usual seed action on a quotient of the two-variable presentation. -/
private abbrev presentationAlgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (e w : A) (q : Polynomial A) (m n : ℕ) : Algebra R (Ring e w q m n) := inferInstance

private theorem presentationTower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (e w : A) (q : Polynomial A) (m n : ℕ) :
    IsScalarTower R A (Ring e w q m n) := by infer_instance

private abbrev presentationModule {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (e w : A) (q : Polynomial A) (m n : ℕ) : Module R (Ring e w q m n) := inferInstance

private theorem presentationFinite {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] (e w : A) (q : Polynomial A) (m n : ℕ)
    (finite : Module.Finite A (Ring e w q m n)) : Module.Finite R (Ring e w q m n) := by
  let := finite
  exact Module.Finite.trans A (Ring e w q m n)

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S] {s i : ℕ}
  (F : FixedSeed p S s) (Z : State p S i) (u : Fin s → S)

local notation "Ω" => ConstantClosure p
local notation "G" => Stage Ω Z.A
local notation "R" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)
local notation "enum" => seedEnumeration (s+1) (ZMod p)
local notation "sz" => size (ι := Fin (s+1)) (k := Ω)
variable (v : F.Witness Z u) (z : (Seed (Fin (s+1)) (ZMod p))) {B : Prepared Z u} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)
local notation "Nxt" => Stage Ω Y.A

/-- The hypotheses on the dividend concern only its current finite support
and the numerical degree cutoff. The actual selected inclusion and ratio
occur in the conclusion. -/
def boundedOrdinaryFactors (v' : F.Witness Y.next u) : Prop := by
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := Affine.finitePresentation F Z u v.toAffine
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing Ω G
  let : Algebra T G := (F.primePolynomialMap Z).toAlgebra
  let : FaithfulSMul T G := (faithfulSMul_iff_algebraMap_injective ..).mpr (F.primePolynomialMap_injective Z)
  let := F.algebra Y.next
  let := F.faithful Y.next
  let nextNormal := v'.normal
  let nextFinite := v'.finite
  let : Algebra R Nxt := F.algebra Y.next
  let : FaithfulSMul R Nxt := F.faithful Y.next
  let : IsIntegrallyClosed Nxt := nextNormal
  let : Module.Finite R Nxt := nextFinite
  let j : G →ₐ[Ω] Nxt := Subalgebra.inclusion (Algebra.adjoin_mono («R» := Ω) Y.inc)
  exact (∀ (P : HeightOnePoint G), P ∈ marked G (prependSeed z enum) i →
    (P.val.asIdeal.map j.toRingHom).IsRadical) ∧
    (z ≠ 0 → IsRadical (algebraMap T G z) → IsRadical (j (algebraMap T G z))) ∧
    ∀ (f : G) (g : Nxt) (r : ℕ), f ≠ 0 → g ∣ j f →
    sz Nxt g < sz Nxt (oldMap Ω Y.A Y.x) →
    2*B.weights.m*r ≤ B.weights.m+B.weights.n →
    2*sz G f < B.weights.m*sz G (geometricEndpoint Z) →
    (∀ P : Zeros f, P.val ∈ marked G (prependSeed z enum) i ∧ affineOrder G P.val f ≤ r) →
    ∃ (b : G) (d : ℕ), b ∣ f ∧ d ≤ r ∧ (g : U) = (b : U)*(Y.y : U)^d

omit [Algebra (ZMod p) U] in
set_option maxHeartbeats 850000 in
theorem selected_ordinary_descent {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hreq : F.protectingPoints Z u v z ⊆ B.request.extraPoints)
    (hJ : B.J = baseLabels a ha Z B.request) (hgood : certifiesOpen F u v B H)
    (v' : F.Witness Y.next u) : boundedOrdinaryFactors F Z u v z Y v' := by
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.separable
  let := Affine.finitePresentation F Z u v.toAffine
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing Ω G
  let : Algebra T G := (F.primePolynomialMap Z).toAlgebra
  let : FaithfulSMul T G := (faithfulSMul_iff_algebraMap_injective ..).mpr (F.primePolynomialMap_injective Z)
  let := F.algebra Y.next
  let := F.faithful Y.next
  let nextNormal := v'.normal
  let nextFinite := v'.finite
  let : Algebra R Nxt := F.algebra Y.next
  let : FaithfulSMul R Nxt := F.faithful Y.next
  let : IsIntegrallyClosed Nxt := nextNormal
  let : Module.Finite R Nxt := nextFinite
  let j : G →ₐ[Ω] Nxt := Subalgebra.inclusion (Algebra.adjoin_mono («R» := Ω) Y.inc)
  let := j.toRingHom.toAlgebra
  let : FaithfulSMul G Nxt := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subalgebra.inclusion_injective _)
  let : IsScalarTower R G Nxt := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : CharP G p := charP_of_injective_algebraMap (algebraMap Ω G).injective p
  let : CharP (FractionRing G) p := IsFractionRing.charP_of_isFractionRing G p
  let Q := v.boundary.choose
  let q := above (IsDiscreteValuationRing.maximalIdeal (BoundaryBase (Fin (s+1)) Ω (K := FractionRing R))) Q
  obtain ⟨adm,hb,hopen⟩ := hgood
  let norm := hopen Y.geometricCubic Y.onOpen
  obtain ⟨η,hx,hy⟩ := ordinary_equiv_over_old Ω Z.A Y.A _
    (by rintro _ ⟨c,rfl⟩; exact ⟨c.val,rfl⟩) B.modelData Y.geometricCubic (Y.x : U) (Y.y : U)
    Y.generated (fun _ => rfl) q norm Y.split Y.geometric_relation
  let D := B.modelData.Next Y.geometricCubic
  let := norm.domain
  let := norm.normal
  let := norm.finite
  let := norm.free
  let : Algebra R D := presentationAlgebra («R» := R) B.modelData.e (B.modelData.b ^ B.modelData.N)
    (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n
  let : IsScalarTower R G D := presentationTower («R» := R) B.modelData.e (B.modelData.b ^ B.modelData.N)
    (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n
  let : FaithfulSMul G D := (faithfulSMul_iff_algebraMap_injective ..).mpr fun x y eq =>
    (FaithfulSMul.algebraMap_injective G Nxt) ((η.commutes x).symm.trans ((congrArg η eq).trans (η.commutes y)))
  let fixedFinite := presentationFinite («R» := R) B.modelData.e (B.modelData.b ^ B.modelData.N)
    (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n norm.finite
  let : Module R D := presentationModule («R» := R) B.modelData.e (B.modelData.b ^ B.modelData.N)
    (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n
  let : Module.Finite R D := fixedFinite
  let : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq R G D]
    exact (FaithfulSMul.algebraMap_injective G D).comp (FaithfulSMul.algebraMap_injective R G))
  let t := oldMap Ω Z.A
  let : Algebra Y.K G := ((algebraMap Ω G).comp Y.K.val.toRingHom).toAlgebra
  have he : t Z.endpoint ≠ 0 := fun eq => Z.nonzero (congrArg (fun v : G => (v : U)) eq)
  have mp := (F.protectingPoints_spec_of_subset Z u v z a ha B hreq hJ Y G t (by ext; rfl) (by intro; rfl)
    (by intro; rfl) he).1
  have hF : Y.probeTail t = B.modelData.tail Y.geometricCubic := by
    simp only [Selected.probeTail,Prepared.modelData,MixedOrdinarySuccessor.Data.tail,
      geometricData,MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
    rfl
  have hw : B.modelData.b^B.modelData.N = t B.P.w := geometric_rhs Z u B.T B.θ B.weights.N B.weights.m B.weights.n
  let x := endpoint B.modelData.e (B.modelData.b^B.modelData.N) (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n
  let y := ratio B.modelData.e (B.modelData.b^B.modelData.N) (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n
  have hx' : η x = oldMap Ω Y.A Y.x := Subtype.ext hx
  have mark (P : HeightOnePoint G) (hP : P ∈ marked G (prependSeed z enum) i) :
      (P.val.asIdeal.map j.toRingHom).IsRadical := by
    apply radical_of_model η
    change (P.val.asIdeal.map (algebraMap G (Ring B.modelData.e (B.modelData.b^B.modelData.N)
      (B.modelData.tail Y.geometricCubic) B.modelData.m B.modelData.n))).IsRadical
    rw [hw, ← hF]
    exact (mp P hP).2
  refine ⟨mark,?_,?_⟩
  · let : Module.Free G Nxt := Module.Free.of_equiv η.toLinearEquiv
    exact fun hz hr => seed_radical_successor z hz enum i hr mark
  intro f g r hf hg hsmall hdeg hgrowth hsupp
  obtain ⟨b,d,hbf,hd,hfactor⟩ := MixedOrdinaryExcess.descend_in_model η f x y r
    (fun c hc hl => MixedOrdinaryExcess.geometric_ordinary_divisor_descends (ι := Fin (s+1)) (k := Ω)
      B.modelData.e (B.modelData.b^B.modelData.N) (B.modelData.tail Y.geometricCubic)
      (Fact.out : p.Prime) adm.ne_char Q v.boundary.choose_spec.1 adm.m_pos
      (MixedIncidence.taggedTail_natDegree_lt _ _ Y.geometricCubic adm.six_lt adm.slot_lt)
      adm.prime hb.pole_pos hb.pole_bound (hb.side Y.geometricCubic) hf hc hl hdeg hgrowth
      (fun P hP => (hsupp ⟨P,hP⟩).2) (fun P hP => by
        rw [hw, ← hF]
        exact (mp P (hsupp ⟨P,hP⟩).1).1)) hg (by rwa [hx'])
  refine ⟨b,d,hbf,hd,?_⟩
  rw [hfactor]
  change (η y : U)^d*(b : U) = _
  rw [hy,mul_comm]

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
