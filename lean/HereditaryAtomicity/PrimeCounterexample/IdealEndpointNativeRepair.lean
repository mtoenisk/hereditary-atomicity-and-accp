import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRepairInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedSeparable
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedRepair
import HereditaryAtomicity.PrimeCounterexample.RootDepth

/-! # Effective balanced jobs on the marked arithmetic states -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree IdealEndpointGluing MixedGeometricSeed
  MixedCommonImage MixedBalanced CharTwoCounterexample BalancedCover TwoEndpointTower
open scoped MixedPrimeAlgebra WithZero TensorProduct
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance 2100] FixedSeed.fractionAlgebra

variable {p d ℓ b i j : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "Ω₀" => ConstantClosure p
local notation "S₀" => ring p d ℓ b hl
local notation "U₀" => U p d
local notation "ι₀" => Option (Fin d)
local notation "R₀" => MvPolynomial ι₀ Ω₀
local instance nativeRepairInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i)
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A

def eligible (x : U₀) : Prop :=
  letI := absoluteAlgebra hl Z
  letI := absoluteFaithful hl Z
  ∃ (_ : IsIntegrallyClosed G) (_ : Module.Finite R₀ G) (a : Z.base.A), (a : U₀)=x ∧
    5 ≤ size (ι := ι₀) (k := Ω₀) G (oldMap Ω₀ Z.base.A a) ∧
    ∀ t : FractionRing Z.base.A, t^p ≠ algebraMap _ _ a

set_option maxHeartbeats 2500000 in
/-- A pending repair survives the separable extension of *arithmetic* fields
even though its norm size is measured on their absolute models. -/
theorem eligible_mono (W : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ j)
    (v : Geometry hl hb Z) (w : Geometry hl hb W) (h : Z.base.A ≤ W.base.A)
    (sep : letI := (Subring.inclusion h).toAlgebra
      letI : FaithfulSMul Z.base.A W.base.A := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective h)
      Algebra.IsSeparable (FractionRing Z.base.A) (FractionRing W.base.A))
    (x : U₀) (old : eligible hl Z x) : eligible hl W x := by
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteAlgebra hl W
  let := absoluteFaithful hl W
  let := v.normal
  let := v.finite
  let := w.normal
  let := w.finite
  let f := Subring.inclusion h
  let := f.toAlgebra
  have : FaithfulSMul Z.base.A W.base.A := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective h)
  let N := MixedCommonImage.Stage Ω₀ W.base.A
  let := finalChartAlgebra Ω₀ h
  have : FaithfulSMul G N := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ e => Subtype.ext (congrArg (fun z : N => (z : U₀)) e))
  have : IsScalarTower R₀ G N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite G N := .of_restrictScalars_finite R₀ _ _
  let := sep
  have : CharP (FractionRing Z.base.A) p := IsFractionRing.charP_of_isFractionRing Z.base.A p
  obtain ⟨_,_,a,ha,hs,hprim⟩ := old
  have hn : oldMap Ω₀ Z.base.A a ≠ 0 := by
    intro he
    have h0 : a=0 := Subtype.ext (congrArg (fun z : G => (z:U₀)) he)
    exact hprim 0 (by simp [h0,(Fact.out : p.Prime).ne_zero])
  refine ⟨w.normal,w.finite,f a,ha,hs.trans_eq (MixedSizeTower.size_algebraMap (ι := ι₀) (k := Ω₀) G N _ hn).symm,?_⟩
  have comp : algebraMap (FractionRing Z.base.A) (FractionRing W.base.A) (algebraMap Z.base.A _ a) =
      algebraMap W.base.A _ (f a) := (IsScalarTower.algebraMap_apply Z.base.A (FractionRing Z.base.A) (FractionRing W.base.A) a).symm.trans
        (IsScalarTower.algebraMap_apply Z.base.A W.base.A (FractionRing W.base.A) a)
  exact comp ▸ primitive_algebraMap_of_isSeparable p (FractionRing Z.base.A) (FractionRing W.base.A) hprim

variable (P : Refinement Z.base) (v : Geometry hl hb Z)

/-- The same selected auxiliary prime certifies the model, every marked
minimum, and the affine gap furnished by its unique geometric boundary. -/
def RepairModel (f : Z.base.A) (L : ℕ) : Prop :=
  letI := absoluteAlgebra hl Z
  letI := absoluteFaithful hl Z
  letI := v.normal
  letI := v.finite
  letI := v.separable
  letI := finalChartAlgebra Ω₀ P.inc
  let g := oldMap Ω₀ Z.base.A f
  let C := FactorCover.Ring g (p*L-smallExponent p L) (smallExponent p L)
  NormalStep (ι := ι₀) (k := Ω₀) G g p L ∧
    Nonempty (C ≃ₐ[G] MixedCommonImage.Stage Ω₀ P.ring) ∧
      ∃ (_ : IsDomain C) (_ : IsIntegrallyClosed C) (_ : Module.Finite R₀ C) (_ : FaithfulSMul R₀ C),
        ∀ (J : Ideal G) (μ : ℝ), (∀ a ∈ J, a≠0 → μ ≤ size (ι := ι₀) (k := Ω₀) G a) →
          ∀ z ∈ J.map (algebraMap G C), z≠0 → μ ≤ size (ι := ι₀) (k := Ω₀) C z

def Served (x : U₀) : Prop :=
  Children Ω₀ p (markedEndpoint Z.base) (markedEndpoint P.enlarge) P.inc x ∧
    (letI := (Subring.inclusion P.inc).toAlgebra
     letI : FaithfulSMul Z.base.A P.ring := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective P.inc)
     Algebra.IsSeparable (FractionRing Z.base.A) (FractionRing P.ring)) ∧
    ∃ (f : Z.base.A), (f : U₀)=x ∧ ∃ L : ℕ, L.Prime ∧ RepairModel hl hb Z P v f L ∧ 6<L ∧
      ∃ g : FactorCover.Ring f (p*L-smallExponent p L) (smallExponent p L) →+* U₀,
        Function.Injective g ∧ g.comp (algebraMap Z.base.A _) = Z.base.A.subtype ∧ P.ring=g.range

set_option maxHeartbeats 1000000 in
theorem serve_job (x : U₀) (hx : eligible hl Z x) :
    ∃ P : Refinement Z.base, Served hl hb Z P v x ∧ Nonempty (Geometry hl hb (Z.after hl P)) := by
  let : Algebra.FiniteType ℤ S₀ := finite_type p d ℓ b hl hb
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := v.normal
  let := v.finite
  let := v.separable
  let := Z.base.ambientAlgebra
  let := Z.base.coefficientAlgebra
  have := Z.base.ambientTower
  have := Z.base.coefficientTower
  let : Finite Z.base.k := Z.base.finiteK
  have : Algebra.IsIntegral Z.base.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : IsDomain (Ω₀ ⊗[Z.base.k] Z.base.A) := v.integral
  obtain ⟨_,_,a,ha,hs,hprim⟩ := hx
  let A := markedEndpoint Z.base
  obtain ⟨N,hN⟩ := MixedBalanced.eventually_marked_geometric_round (ι := ι₀) (k := Z.base.k) (Ω := Ω₀)
    A p v.boundary.choose v.boundary.choose_spec.1 a hprim (by linarith)
  obtain ⟨L,hL,prime⟩ := Nat.exists_infinite_primes (max N 7)
  obtain ⟨⟨step,g,inj,acts,prep,fin,children,sep,tensor,model⟩,dom,norm,fs,faith,_,floor⟩ := hN L ((le_max_left N 7).trans hL) prime
  let C := FactorCover.Ring a (p*L-smallExponent p L) (smallExponent p L)
  let j := algebraMap Z.base.A C
  let B := TwoEndpointTower.Stage.image g (fun b => j (A.endpoint b)) (j A.ratio)
  let P : Refinement Z.base := ⟨B.ring,prep.le,fin⟩
  obtain ⟨e,_,_⟩ := model
  let : Algebra R₀ (MixedCommonImage.Stage Ω₀ P.ring) := absoluteAlgebra hl (Z.after hl P)
  let : FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ P.ring) := absoluteFaithful hl (Z.after hl P)
  have tower : letI := finalChartAlgebra Ω₀ P.inc
               IsScalarTower R₀ G (MixedCommonImage.Stage Ω₀ P.ring) := by
    let := finalChartAlgebra Ω₀ P.inc
    exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  have geo : P.enlarge.geometricallyIntegral := @tensor P.enlarge.coefficientAlgebra P.enlarge.coefficientTower
  exact ⟨P,⟨ha ▸ children,sep,a,ha,L,prime,⟨step,⟨e⟩,dom,norm,fs,faith,floor⟩,by omega,g,inj,acts,rfl⟩,
    v.after_repair hl P a L tower geo step e⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
