import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRun
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticFractionSteps

/-! # Separable arithmetic fraction transitions on the marked run -/

noncomputable section
set_option maxHeartbeats 1000000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedCommonImage
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0 < ℓ} {hb : 1 < b} {hℓb : ℓ ≤ b}
open MarkedSeed MixedGeometricSeed
open scoped MixedPrimeAlgebra
local notation "S₀" => MarkedSeed.ring p d ℓ b hl
local notation "Ω₀" => ConstantClosure p
local instance nativeFractionsInstance1 : Algebra Ω₀ (MarkedSeed.U p d) :=
  (ambientConstants (Option (Fin d)) Ω₀).toAlgebra

/-- The fraction inclusion for two subrings of the union domain. -/
def subringFraction {D : Type*} [CommRing D] [IsDomain D] {A B : Subring D} (h : A≤B) :
    FractionRing A →+* FractionRing B :=
  IsFractionRing.lift (g := (algebraMap B (FractionRing B)).comp (Subring.inclusion h))
    ((IsFractionRing.injective B (FractionRing B)).comp (Subring.inclusion_injective h))

theorem subringFraction_old {D : Type*} [CommRing D] [IsDomain D] {A B : Subring D}
    (h : A≤B) (a : A) : subringFraction h (algebraMap A _ a) =
      algebraMap B _ (Subring.inclusion h a) := IsFractionRing.lift_algebraMap _ _

namespace MarkedSeed.FairRun

variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
  {requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (MarkedSeed.ring p d ℓ b hl) ℓ i),
    Finset (Z.base.A →+* (ConstantClosure p))} (W : FairRun hl hb hℓb a ha requests)
local notation "V" => W.run

/-- An idle round has the identity fraction transition. A served round has
the separable fraction extensions of its actual ordinary and balanced components. -/
theorem arithmetic_separable (i : ℕ) : SeparableInclusion ((V).increasing (Nat.le_succ i)) := by
  let R := (V).round i
  let Y := R.selected
  have ordinary : SeparableInclusion Y.inc := by
    let : Algebra ((V).state i).base.A Y.A := (Subring.inclusion Y.inc).toAlgebra
    have : FaithfulSMul ((V).state i).base.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (Subring.inclusion_injective Y.inc)
    obtain ⟨_,_,_,_,_,⟨z,_,_,cert⟩,_⟩ := W.selection i
    apply separableInclusion_of_fractionAlgebra Y.inc rfl
    let := absoluteAlgebra hl ((V).state i)
    let := absoluteFaithful hl ((V).state i)
    let := absoluteTower hl ((V).state i)
    exact Y.separable_of_geometry (W.geometric i).integral cert
  have post : SeparableInclusion ((V).post i).inc := by
    cases job : W.job i with
    | none =>
      rw [W.idle i job]
      exact SeparableInclusion.refl _
    | some x =>
      obtain ⟨_,_,sep,_⟩ := W.served i x job
      let : Algebra ((V).round i).selected.next.base.A ((V).post i).ring := (Subring.inclusion ((V).post i).inc).toAlgebra
      have : FaithfulSMul ((V).round i).selected.next.base.A ((V).post i).ring := (faithfulSMul_iff_algebraMap_injective ..).mpr
        (Subring.inclusion_injective ((V).post i).inc)
      exact separableInclusion_of_fractionAlgebra ((V).post i).inc rfl sep
  have move {A B C : Subring (MarkedSeed.U p d)} (eq : B = C) {h : A ≤ B} {j : A ≤ C}
      (s : SeparableInclusion h) : SeparableInclusion j := by subst C; exact s
  have s : SeparableInclusion ((V).ordinary_le_next i) :=
    move (congrArg (fun Z => Z.base.A) ((V).next_eq i)).symm post
  exact SeparableInclusion.trans _ _ ordinary s

/-- The stage as a subring of the union has the same separable fraction
transition as the physical subring of the common overfield. -/
theorem internal_separable (i : ℕ) :
    letI := (subringFraction ((V).stage_mono (Nat.le_succ i))).toAlgebra
    Algebra.IsSeparable (FractionRing ((V).stage i)) (FractionRing ((V).stage (i+1))) := by
  let h := (V).increasing (Nat.le_succ i)
  let h' := (V).stage_mono (Nat.le_succ i)
  let a := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing ((V).ring i))
    (L := FractionRing ((V).stage i)) ((V).stageEquiv i)
  let b := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing ((V).ring (i+1)))
    (L := FractionRing ((V).stage (i+1))) ((V).stageEquiv (i+1))
  let := (inclusionFraction h).toAlgebra
  let := (subringFraction h').toAlgebra
  have : Algebra.IsSeparable (FractionRing ((V).ring i)) (FractionRing ((V).ring (i+1))) := W.arithmetic_separable i
  apply Algebra.IsSeparable.of_equiv_equiv a b
  apply IsFractionRing.ringHom_ext (A := (V).ring i)
  intro x
  change subringFraction h' (a (algebraMap _ _ x)) = b (inclusionFraction h (algebraMap _ _ x))
  simp only [a,b,IsFractionRing.ringEquivOfRingEquiv_algebraMap,inclusionFraction_old,subringFraction_old]
  rfl

end MarkedSeed.FairRun
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
