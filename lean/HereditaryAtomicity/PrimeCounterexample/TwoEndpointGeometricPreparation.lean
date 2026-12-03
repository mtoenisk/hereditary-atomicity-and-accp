import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRefinement
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedGeometricRound
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticFractionSteps
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState

/-! # Realizing a fair balanced request on the actual two-endpoint geometric stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedRoundPreparation MixedBalanced MixedPrincipalSize MixedDivisorDegree
open scoped MixedPrimeAlgebra Classical TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U}
  (F : FixedSeed p S s) (u : Fin s → S) (Z : State p S i)
local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.A

def certifiedSize (v : F.Witness Z.toBase u) (b : Z.A) : ℝ := by
  let := F.algebra Z.toBase
  let := F.faithful Z.toBase
  let := v.normal
  let := v.finite
  exact size (ι := Fin (s+1)) (k := Ω₀) G (MixedCommonImage.oldMap Ω₀ Z.A b)

omit [Algebra (ZMod p) U] in
/-- The norm size is independent of the choices of moving projection and
boundary point packaged with the geometric witness. -/
theorem certifiedSize_eq (v v' : F.Witness Z.toBase u) (b : Z.A) :
    certifiedSize F u Z v b = certifiedSize F u Z v' b := rfl

def scheduledSize (b : Z.A) : ℝ := if h : Nonempty (F.Witness Z.toBase u) then
  certifiedSize F u Z h.some b else 0

omit [Algebra (ZMod p) U] in
theorem scheduledSize_eq (v : F.Witness Z.toBase u) (b : Z.A) :
    scheduledSize F u Z b = certifiedSize F u Z v b := by
  rw [scheduledSize,dite_eq_left ⟨v⟩]
  rfl

def preparationRefinement (B : Stage U) (before : Preparation Z.marked B)
    (hf : (Subring.inclusion before.le).Finite) : Refinement Z.toBase := ⟨B.ring,before.le,hf⟩

omit [CharP U p] [Algebra (ZMod p) U] in
theorem afterPreparation_eq (B : Stage U) (before : Preparation Z.marked B)
    (hf : (Subring.inclusion before.le).Finite) :
    Z.afterPreparation B before hf = (preparationRefinement Z B before hf).enlarge := by
  have h : B.endpoint (colour i) = Subring.inclusion before.le Z.endpoint := by
    apply Subtype.ext
    exact (before.keep _).trans (congrArg Subtype.val Z.active)
  simp only [State.afterPreparation,preparationRefinement,Refinement.enlarge,h]
  rfl

/-- Identity and genuine balanced repairs are distinguished by the same
geometric factor-cover model used to prove the estimates on new elements. -/
def preparationModel (v : F.Witness Z.toBase u) (B : Stage U) (h : Preparation Z.marked B)
    (hf : (Subring.inclusion h.le).Finite) : Prop :=
  preparationRefinement Z B h hf = Refinement.identity Z.toBase ∨ ∃ (f : Z.A) (L : ℕ), FixedSeed.BalancedModel F u (preparationRefinement Z B h hf) v f L

variable [IsAlgClosed U] [Algebra.FiniteType ℤ S]

omit [IsAlgClosed U] in
private theorem separable_inclusion_of_computed {A B : Subring U} (le : A ≤ B)
    (sep : let := (Subring.inclusion le).toAlgebra
      let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective le)
      Algebra.IsSeparable (FractionRing A) (FractionRing B)) : SeparableInclusion le := by
  let := (Subring.inclusion le).toAlgebra
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective le)
  exact separableInclusion_of_fractionAlgebra le rfl sep

omit [Algebra (ZMod p) U] in
/-- The same balanced split serves the scheduled element, extends every
point along both children, and supplies the next normal geometric witness
and tensor-domain certificate. -/
theorem balanced_preparation (v : F.Witness Z.toBase u) (hdom : Z.toBase.geometricallyIntegral)
    (w : U) (valid : Eligible p Z.marked (scheduledSize F u Z) w) :
    ∃ (B : Stage U) (before : Preparation Z.marked B) (hf : (Subring.inclusion before.le).Finite),
      Children Ω₀ p Z.marked B before.le w ∧
      Nonempty (F.Witness (Z.afterPreparation B before hf) u) ∧
      (Z.afterPreparation B before hf).geometricallyIntegral ∧ SeparableInclusion before.le ∧
      preparationModel F u Z v B before hf := by
  obtain ⟨f,hf,h5,hprim⟩ := valid
  let := F.algebra Z.toBase
  let := F.faithful Z.toBase
  let := F.tower Z.toBase
  let := v.normal
  let := v.finite
  let := v.separable
  let := Z.toBase.ambientAlgebra
  let := Z.toBase.coefficientAlgebra
  let := Z.toBase.ambientTower
  let := Z.toBase.coefficientTower
  let : IsDomain (Ω₀ ⊗[Z.k] Z.A) := hdom
  let : Algebra.IsIntegral Z.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  let := Z.finiteK
  have hsize : 3 ≤ size (ι := Fin (s+1)) (k := Ω₀) G (MixedCommonImage.oldMap Ω₀ Z.A f) := by
    rw [scheduledSize_eq F u Z v f] at h5
    change 5 ≤ size (ι := Fin (s+1)) (k := Ω₀) G (MixedCommonImage.oldMap Ω₀ Z.A f) at h5
    linarith
  let : SMul Z.k U := Z.toBase.ambientAlgebra.toSMul
  let : Algebra Z.k Z.marked.ring := Z.toBase.coefficientAlgebra
  let : IsScalarTower Z.k Z.marked.ring U :=
    IsScalarTower.of_algebraMap_eq (R := Z.k) (S := Z.marked.ring) (A := U) fun _ => rfl
  let : IsDomain (Ω₀ ⊗[Z.k] Z.marked.ring) := hdom
  let : Algebra (Seed (Fin (s+1)) Ω₀) (MixedCommonImage.Stage Ω₀ Z.marked.ring) := F.algebra Z.toBase
  let : FaithfulSMul (Seed (Fin (s+1)) Ω₀) (MixedCommonImage.Stage Ω₀ Z.marked.ring) := F.faithful Z.toBase
  let : Module.Finite (Seed (Fin (s+1)) Ω₀) (MixedCommonImage.Stage Ω₀ Z.marked.ring) := v.finite
  let : IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ Z.marked.ring) := v.normal
  let : StageFractionSeparable (Seed (Fin (s+1)) Ω₀) (MixedCommonImage.Stage Ω₀ Z.marked.ring) := v.separable
  obtain ⟨N,hN⟩ := eventually_geometric_round (ι := Fin (s+1)) (k := Z.k) (Ω := Ω₀)
    Z.marked p v.boundary.choose v.boundary.choose_spec.1 f hprim hsize
  obtain ⟨L,hL,prime⟩ := Nat.exists_infinite_primes N
  obtain ⟨normal,g,hg,hbase,before,finite,children,sep,tensor,η,-⟩ := hN L hL prime
  let P := preparationRefinement Z _ before finite
  have model : FixedSeed.BalancedModel F u P v f L := ⟨normal,⟨η⟩⟩
  refine ⟨_,before,finite,hf ▸ children,?_,?_,?_,Or.inr ⟨f,L,model⟩⟩
  · rw [afterPreparation_eq]
    exact FixedSeed.balancedWitness F u P v f L model
  · rw [afterPreparation_eq]
    exact @tensor P.enlarge.coefficientAlgebra P.enlarge.coefficientTower
  · exact separable_inclusion_of_computed before.le sep

omit [Algebra (ZMod p) U] in
/-- A vacant fair slot keeps the original ring. An occupied slot produces
the actual balanced ring of the served element over the same constants. -/
theorem prepare_job (v : F.Witness Z.toBase u) (tensor : Z.toBase.geometricallyIntegral)
    (job : Option U)
    (valid : ∀ w, job = some w → Eligible p Z.marked (scheduledSize F u Z) w) :
    ∃ (B : Stage U) (h : Preparation Z.marked B) (hf : (Subring.inclusion h.le).Finite),
      (∀ w, job = some w → Children Ω₀ p Z.marked B h.le w) ∧
      Nonempty (F.Witness (Z.afterPreparation B h hf) u) ∧
      (Z.afterPreparation B h hf).geometricallyIntegral ∧ SeparableInclusion h.le ∧
      preparationModel F u Z v B h hf := by
  cases job with
  | none =>
    let h := Preparation.refl Z.marked
    let hf : (Subring.inclusion h.le).Finite := RingHom.Finite.of_surjective _ Function.surjective_id
    refine ⟨Z.marked,h,hf,(fun _ eq => by cases eq),?_,?_,?_,Or.inl rfl⟩
    · rw [afterPreparation_eq]
      change Nonempty (F.Witness (Refinement.identity Z.toBase).enlarge u)
      simpa using (show Nonempty (F.Witness Z.toBase u) from ⟨v⟩)
    · exact tensor
    · exact SeparableInclusion.refl Z.A
  | some w =>
    obtain ⟨B,h,hf,children,geom,integral,sep,model⟩ := balanced_preparation F u Z v tensor w (valid w rfl)
    exact ⟨B,h,hf,fun z eq => (Option.some.inj eq) ▸ children,geom,integral,sep,model⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
