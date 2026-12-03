import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeConstruction
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRawGeometry
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStartDimension
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunNormality

/-! # The marked pair on the same normal arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedGeometricSeed
open scoped MixedPrimeAlgebra TensorProduct Classical nonZeroDivisors

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0 < ℓ} {hb : 1 < b} {hℓb : ℓ ≤ b}
local notation "Ω₀" => ConstantClosure p
local notation "S₀" => ring p d ℓ b hl
local notation "u₀" => retained p d ℓ b hl hb
local notation "I₀" => ideal p d ℓ b hl hb
local notation "t₀" => parameter p d ℓ b hl hb
local notation "s₀" => root p d ℓ b hl hb
local instance nativeUnionInstance1 : Algebra Ω₀ (U p d) := (ambientConstants (Option (Fin d)) Ω₀).toAlgebra

variable {ρ : Type} [Fintype ρ] {a : ρ → (ring p d ℓ b hl)} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
  {requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i), Finset (Z.base.A →+* (ConstantClosure p))}
  (W : FairRun hl hb hℓb a ha requests)
local notation "V" => W.run

local instance nativeUnionStateAlgebra (i : ℕ) :
    Algebra (MixedDivisorDegree.Seed (Option (Fin d)) Ω₀) (MixedCommonImage.Stage Ω₀ ((V).state i).base.A) :=
  absoluteAlgebra hl ((V).state i)
local instance nativeUnionStateFaithful (i : ℕ) :
    FaithfulSMul (MixedDivisorDegree.Seed (Option (Fin d)) Ω₀) (MixedCommonImage.Stage Ω₀ ((V).state i).base.A) :=
  absoluteFaithful hl ((V).state i)

theorem FairRun.initial_ideal : ((V).state 0).fixedIdeal I₀ = ((V).state 0).J := by
  rw [W.start]
  change (I₀).map (RingHom.id S₀) = I₀
  exact Ideal.map_id _

theorem FairRun.stages_radical (i : ℕ) :
    (((V).state 0).J.map (Subring.inclusion ((V).increasing (Nat.zero_le i)))).IsRadical :=
  (V).radical_stages I₀ W.initial_ideal (fun j => ((V).state j).radical_of_absolute _
    (W.geometric j).integral (W.geometric j).fixed) i

theorem FairRun.residual_eq :
    (V).residual 0 = Ideal.span {(V).seedIntoUnion t₀,(V).seedIntoUnion s₀} := by
  let f : S₀ →+* (V).ring 0 := Subring.inclusion ((V).state 0).base.inc
  let g := (V).intoUnion 0
  rw [IdealEndpointAdaptiveTower.Run.residual,←W.initial_ideal]
  change (((I₀).map f).map g) = _
  rw [Ideal.map_map]
  change (Ideal.span {t₀,s₀} : Ideal S₀).map ((V).seedIntoUnion) = _
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]

/-- Both distinguished elements of the final ring are nonzero, and every
squarefree finite product of selected ratios divides both. Their ideal is
radical as well as invertible in the fraction field of this ring. -/
theorem FairRun.pair_geometry :
    let t := (V).seedIntoUnion t₀
    let s := (V).seedIntoUnion s₀
    t ≠ 0 ∧ s ≠ 0 ∧ (Ideal.span {t,s} : Ideal (V).unionRing).IsRadical ∧
      IsUnit ((Ideal.span {t,s} : Ideal (V).unionRing) : FractionalIdeal (V).unionRing⁰ (FractionRing (V).unionRing)) ∧
      ∀ I : Finset ℕ, (∏ i ∈ I, (V).ratio i) ∣ t ∧ (∏ i ∈ I, (V).ratio i) ∣ s := by
  dsimp only
  have inj : Function.Injective (V).seedIntoUnion := fun _ _ e =>
    Subtype.ext (congrArg (fun z : (V).unionRing => (z:U p d)) e)
  rw [←W.residual_eq]
  refine ⟨(map_ne_zero_iff _ inj).mpr (fun he => parameter_ne p d ℓ b hl hb (congrArg Subtype.val he)),
    (map_ne_zero_iff _ inj).mpr (root_ne hl hb),(V).radical_zero (fun i => ⟨i,le_rfl,W.stages_radical i⟩),
    (V).invertible_zero,fun I => ⟨(V).squarefree_dvd I ?_,(V).squarefree_dvd I ?_⟩⟩
  · rw [W.residual_eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [W.residual_eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem FairRun.dimension :
    ringKrullDim (V).unionRing = (d+1 : ℕ) ∧
      Algebra.trdeg (ZMod p) (FractionRing (V).unionRing) = (d+1 : ℕ) :=
  dimensions p d ℓ b hl hb V

theorem FairRun.normal :
    IsIntegrallyClosed (V).unionRing :=
  (V).arithmetic_normal fun i => ((V).state i).base.normal_of_geometric
    (W.geometric i).integral (W.geometric i).normal

theorem FairRun.geometric_normal (L : Type*) [Field L] [Algebra (FinalConstants p (V).C) L]
    [Algebra.IsAlgebraic (FinalConstants p (V).C) L] :
    IsDomain (L ⊗[FinalConstants p (V).C] (V).unionRing) ∧
      IsIntegrallyClosed (L ⊗[FinalConstants p (V).C] (V).unionRing) :=
  (V).geometric_normality_of_stages (fun i => (W.geometric i).integral) (fun i => (W.geometric i).normal) L

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
