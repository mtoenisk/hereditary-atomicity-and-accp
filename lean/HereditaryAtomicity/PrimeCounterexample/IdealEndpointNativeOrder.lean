import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalValues
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeUnion

/-! # The order of the fixed marked parameter on the final affine models -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap MixedAffineFormula MixedZeroOrders AffinePerfection IdealEndpointSeed
  IdealEndpointPair Factorization CharTwoCounterexample CharTwoCounterexample.StageUnion
  CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra Classical
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => MarkedSeed.U p d
local instance nativeOrderInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance nativeOrderInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local instance nativeOrderInstance3 : Algebra R₀ U₀ := finalPolynomialAlgebra hl hb W.run
local notation "G₀" => W.run.finalModels (known_coordinates hl hb W.run)
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric
local notation "I₀" => ideal p d ℓ b hl hb
local notation "t₀" => parameter p d ℓ b hl hb
local notation "s₀" => root p d ℓ b hl hb

local instance nativeOrderInstance4 (i : ℕ) : IsNoetherianRing (G₀ i) := finalNoetherian hl hb (V) W.geometric i
local instance nativeOrderInstance5 (i : ℕ) : FaithfulSMul R₀ (G₀ i) := finalFaithful hl hb (V) i
local instance nativeOrderInstance6 (i : ℕ) : IsIntegrallyClosed (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).1
local instance nativeOrderInstance7 (i : ℕ) : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).2

theorem fixed_order (i : ℕ) :
    let Z := (V).state i
    let t := oldMap K∞ Z.base.A (Subring.inclusion Z.base.inc t₀)
    ∀ P : HeightOnePoint (G₀ i), t ∈ P.val.asIdeal → affineOrder (G₀ i) P t = ℓ := by
  let Z := (V).state i
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let : IsNoetherianRing (MixedCommonImage.Stage K∞ Z.base.A) := finalNoetherian hl hb (V) W.geometric i
  let : IsIntegrallyClosed (MixedCommonImage.Stage K∞ Z.base.A) := (final_finite_normal hl hb (V) W.geometric i).1
  let J := (Z.fixedIdeal I₀).map (oldMap K∞ Z.base.A)
  let f := (oldMap K∞ Z.base.A).comp (Subring.inclusion Z.base.inc)
  have hred := radical_at_constants (W.geometric i) K∞ act (oldConstants_le («V» := (V)) i) (W.geometric i).fixed
  have hJ : J = (I₀).map f := Ideal.map_map ..
  have hp : J^ℓ = Ideal.span {f t₀} := by
    rw [hJ,←Ideal.map_pow,power p d ℓ b hl hb hℓb,Ideal.map_span,Set.image_singleton]
  exact marked_order_eq J hred hl.ne' (fun eq => parameter_ne p d ℓ b hl hb
    (congrArg (fun z : G₀ i => (z:U₀)) eq)) hp

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun
