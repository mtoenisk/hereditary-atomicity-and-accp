import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryPoleStep
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPolicyGeometry
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedModel
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStageBound

/-! # Advancing the geometric invariant on the selected arithmetic model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open IdealEndpointGluing MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree
  MixedCommonImage MixedInfinityNorm IsDedekindDomain IdealEndpointExponents Polynomial
  MixedSpecialization MixedOrdinary
open CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra WithZero Polynomial nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- Boundary evaluation on an abstract affine stage, before restricting the
algebra structure to an embedded subring. -/
def markedBoundaryVal {κ τ D : Type} [Field κ] [Nonempty τ] [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Algebra (Seed τ κ) D] [FaithfulSMul (Seed τ κ) D]
    [Module.Finite (Seed τ κ) D] [Algebra.IsSeparable (FractionRing (Seed τ κ)) (FractionRing D)]
    (Q : BoundaryFibre (ι := τ) (k := κ) D) : Valuation (FractionRing D) ℤᵐ⁰ :=
  (above (IsDiscreteValuationRing.maximalIdeal (BoundaryBase τ κ (K := FractionRing (Seed τ κ)))) Q).valuation _

attribute [local instance 2100] FixedSeed.fractionAlgebra

variable {p ℓ s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} {Z : Stage p S ℓ i}
    {u : Fin s → S} {I : Ideal S} {ι : Type} [Finite ι] [Nonempty ι]
local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "R₀" => Seed ι Ω₀
local notation "K₁" => FractionRing G
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal (BoundaryBase ι Ω₀ (K := FractionRing R₀))
local notation "tG" => oldMap Ω₀ Z.base.A
variable [Algebra (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
  [FaithfulSMul (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
variable (v : Z.Geometry u I ι) {B : Prepared Z.base u} {q : ℕ}
  {Δ : MvPolynomial (Fin 4) (ConstantClosure p)}

def Stage.Geometry.newton (B : Prepared Z.base u) (q : ℕ) : Prop := by
  let := v.finite
  let := v.normal
  let := v.separable
  let w := markedBoundaryVal (τ := ι) (κ := Ω₀) v.boundary.choose
  let α := algebraMap G K₁
  exact MarkedExponents w (α (tG Z.base.endpoint)) (α (tG B.P.w)) (geometricZeroTail Z B.T)
    (α.comp (algebraMap Ω₀ G)) p ℓ q B.weights.n

variable (Y : Selected Z B q Δ)
local notation "N" => MixedCommonImage.Stage Ω₀ Y.A
variable [Algebra (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Y.A)]
  [FaithfulSMul (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Y.A)]

private local instance : Algebra R₀ (MixedCommonImage.Stage Ω₀ Y.next.base.A) :=
  inferInstanceAs (Algebra R₀ N)
private local instance : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ Y.next.base.A) :=
  inferInstanceAs (FaithfulSMul R₀ N)


/-- The signed pole on the selected absolute model, measured in the intrinsic
sizes of the two literal models with their fixed polynomial projection. -/
def Selected.signedPole (w : Y.next.Geometry u I ι) : Prop := by
  let := v.normal
  let := v.finite
  let : IsIntegrallyClosed N := w.normal
  let : Module.Finite R₀ N := w.finite
  let := finalChartAlgebra Ω₀ Y.inc
  exact SignedNewtonPole (algebraMap G N) (tG Z.base.endpoint) (oldMap Ω₀ Y.A Y.y)
    B.weights.m B.weights.n q (size (ι := ι) (k := Ω₀) G) (size (ι := ι) (k := Ω₀) N)

omit [Finite ι] in
set_option maxHeartbeats 1500000 in
/-- The actual selected ordinary component supplies the entire inductive
state for the next round, including its moving raw projection, two radical
marks, intrinsic unique place, and the positive residual pole. -/
theorem Selected.next_invariant_with_pole [IsAlgClosed U] [Algebra.FiniteType ℤ S]
    (tower : letI := finalChartAlgebra Ω₀ Y.inc; IsScalarTower R₀ G N)
    (hl : 0 < ℓ) (tag : TagBound Z B) (hside : v.newton B q)
    {z : Z.base.A} (hz : z ≠ 0) (hprefix : Z.fixedIdeal I = Ideal.span {z}*Z.J)
    (cert : Y.certifiesGeometry (Z.fixedIdeal I) z) :
    ∃ w : Y.next.Geometry u I ι, Y.signedPole v w := by
  let := v.finite
  let := v.normal
  let := v.flat
  let := v.separable
  let := finalChartAlgebra Ω₀ Y.inc
  have : FaithfulSMul G N := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun a : N => (a : U)) e))
  have : IsScalarTower G N U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := tower
  let := oldAlgebra Ω₀ Z.base.A
  have hκ : Set.range ((algebraMap Ω₀ U).comp Y.K.val.toRingHom) ⊆ Set.range (algebraMap Ω₀ U) := by
    rintro _ ⟨c,rfl⟩; exact ⟨c.val,rfl⟩
  let e := Y.modelChart Ω₀ hκ
  let J := Z.J.map tG
  let C := extension J (Y.y : U)
  have geom := cert.2.1
  let : Module.Finite G C := geom.finite
  let : Module.Projective G C := geom.projective
  let : IsIntegrallyClosed C := geom.normal
  let : Module.Finite G N := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let : Module.Projective G N := Module.Projective.of_equiv' e.symm.toLinearEquiv
  let : Module.Finite R₀ N := Module.Finite.trans G N
  let : Module.Flat R₀ N := Module.Flat.trans R₀ G N
  let : IsIntegrallyClosed N := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  let : CharP G p := charP_of_injective_algebraMap (algebraMap Ω₀ G).injective p
  let : CharP K₁ p := IsFractionRing.charP_of_isFractionRing G p
  let H := tG Z.base.endpoint
  let W := tG B.P.w
  let yy := oldMap Ω₀ Y.A Y.y
  let HH := oldMap Ω₀ Y.A Y.H'
  let Q := v.boundary.choose
  let w := markedBoundaryVal (τ := ι) (κ := Ω₀) Q
  let α := algebraMap G K₁
  let cs := (algebraMap Y.K Ω₀) ∘ coordinates Y.coeff
  let a := fun j : B.T.slots => tG (B.T.a j)
  let F := taggedTail a Subtype.val (cs 0) (cs 1) (cs 2) (cs 3)
  have hs : MarkedExponents w (α H) (α W) (geometricZeroTail Z B.T)
      (α.comp (algebraMap Ω₀ G)) p ℓ q B.weights.n := hside
  have hF := MixedIncidence.taggedTail_natDegree_lt a Subtype.val cs B.six (fun j => B.bound _ j.property)
  have hc : correctedTail (geometricZeroTail Z B.T) (α.comp (algebraMap Ω₀ G)) cs = F.map α :=
    correctedTail_tagged α a Subtype.val cs
  have root : aeval yy (eliminant H W F B.weights.m B.weights.n q) = 0 := by
    apply Subtype.ext
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom G N U) yy _).symm.trans (selected_root_geometric Z Y)
  have split : algebraMap G N H = HH*yy^ℓ := Subtype.ext Y.split.symm
  obtain ⟨sep,T,hT,_,pole,signed⟩ := marked_pole_successor (ι := ι) (Fact.out : p.Prime)
    Q v.boundary.choose_spec.1 H W HH yy F Y.m_eq v.boundary.choose_spec.2 split root
    (e.toLinearEquiv.finrank_eq.trans geom.rank_eq) hF (by
      dsimp only
      rw [Y.m_eq]
      have hqp : 0<q := Nat.pos_of_ne_zero (fun h => hs.m_pos.ne' (by simp [h]))
      refine ⟨hqp,hs.m_pos,hs.prime_degree,hs.tame_degree,hs.pole_lt,?_⟩
      intro j _
      change w (((F-Polynomial.C W).map α).coeff j)^(ℓ*q+B.weights.n) ≤ w ((α H)^q)^(B.weights.n-j)
      rw [Polynomial.map_sub,Polynomial.map_C,←hc]
      exact hs.side cs j)
  let := sep
  obtain ⟨integral,red,res,smooth,nz,pre⟩ := Y.next_fixed_geometry I z v.integral hz hprefix cert
  let P := Algebra.adjoin (ZMod p) (insert Y.H' (Set.range (Subring.inclusion (Z.base.inc.trans Y.inc) ∘ u)))
  let : Module.Finite P Y.A := Y.finite_projection hl v.projection tag
  exact ⟨⟨inferInstanceAs (IsIntegrallyClosed N),inferInstanceAs (Module.Finite R₀ N),
    inferInstanceAs (Module.Flat R₀ N),Algebra.IsSeparable.trans (FractionRing R₀) K₁ (FractionRing N),
    smooth,integral,inferInstanceAs (Algebra.IsIntegral P Y.A),
    red,res,⟨_,nz,pre⟩,T,hT,pole⟩,signed⟩

omit [Finite ι] in
theorem Selected.next_invariant [IsAlgClosed U] [Algebra.FiniteType ℤ S]
    (tower : letI := finalChartAlgebra Ω₀ Y.inc; IsScalarTower R₀ G N)
    (hl : 0 < ℓ) (tag : TagBound Z B) (hside : v.newton B q)
    {z : Z.base.A} (hz : z ≠ 0) (hprefix : Z.fixedIdeal I = Ideal.span {z}*Z.J)
    (cert : Y.certifiesGeometry (Z.fixedIdeal I) z) :
    Nonempty (Y.next.Geometry u I ι) :=
  ⟨(Y.next_invariant_with_pole v tower hl tag hside hz hprefix cert).choose⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
