import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAbsoluteHalves
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointClosureSize
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricPolicy

/-! # Normalized sizes on the actual selected alternating history -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree CharTwoCounterexample.StageUnion
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] {S : Subring U}
    {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible) (F : FixedSeed p S s)
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "sz" => size (ι := Fin (s+1)) (k := Ω)
local notation "G" => V.absoluteHalves F
variable [let := F.ambientSeed; ∀ i, IsIntegrallyClosed (V.absoluteHalves F i)]
    [let := F.ambientSeed; ∀ i, Module.Finite (Seed (Fin (s+1)) (ConstantClosure p)) (V.absoluteHalves F i)]
    [let := F.ambientSeed; ∀ i, FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p)) (V.absoluteHalves F i)]
def absoluteLength : NonnegativeAdditiveLength V.run.domain := by
  let := F.ambientSeed
  exact V.closureLength G (V.absolute_contains F)

local notation "L" => V.absoluteLength F

set_option maxHeartbeats 800000 in
/-- The arithmetic union and its geometric computation agree in every
occurrence of the same function on the old, prepared, or selected stage. -/
theorem length_at {i : ℕ} (Z : MixedAdaptiveTower.State p S i) (v : F.Witness Z u)
    (j : ℕ) (h : F.fixedCarrier Z = G j) (a : Z.A) (x : V.run.domain) (hx : (x : U) = a) :
    let := F.algebra Z
    let := F.faithful Z
    let := v.normal
    let := v.finite
    (L).degree x = sz (MixedCommonImage.Stage Ω Z.A) (MixedCommonImage.oldMap Ω Z.A a) := by
  let := F.ambientSeed
  let := F.algebra Z
  let := F.faithful Z
  let := v.normal
  let := v.finite
  let e := F.carrierEquiv rfl Z (G j) (congrArg Subalgebra.toSubring h)
  let z := MixedCommonImage.oldMap Ω Z.A a
  change (MixedUnionSize.length G).degree (V.toClosure G (V.absolute_contains F) x) = _
  have image : V.toClosure G (V.absolute_contains F) x = inclusion G j (e z) := by
    apply Subtype.ext
    exact (Subring.coe_inclusion (V.unionSubring_le G (V.absolute_contains F)) x).trans hx
  exact (congrArg (MixedUnionSize.length G).degree image).trans
    ((MixedUnionSize.length_inclusion G j (e z)).trans (MixedOrdinaryExcess.size_equiv e z))

theorem length_scheduled (i : ℕ) (v : F.Witness (V.stage i).toBase u) (a : (V.stage i).A) :
    scheduledSize F u (V.stage i) a = (L).degree (V.run.inc i a) := by
  let := F.ambientSeed
  rw [scheduledSize_eq F u (V.stage i) v]
  exact (V.length_at F _ v (2*i) (V.absoluteHalf_even F i).symm a (V.run.inc i a) rfl).symm

set_option maxHeartbeats 800000 in
theorem length_chosen (i : ℕ) (v : F.Witness (V.choice i).chosen.next u)
    (a : (V.choice i).chosen.A) (x : V.run.domain) (hx : (x : U) = a) :
    let := F.algebra (V.choice i).chosen.next
    let := F.faithful (V.choice i).chosen.next
    let : Algebra R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := F.algebra (V.choice i).chosen.next
    let : FaithfulSMul R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := F.faithful (V.choice i).chosen.next
    let : IsIntegrallyClosed (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := v.normal
    let : Module.Finite R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := v.finite
    (L).degree x = sz (MixedCommonImage.Stage Ω (V.choice i).chosen.A)
      (MixedCommonImage.oldMap Ω (V.choice i).chosen.A a) := by
  let := F.ambientSeed
  exact V.length_at F (V.choice i).chosen.next v (2*(i+1))
    ((V.chosen_carrier F i).symm.trans (V.absoluteHalf_even F (i+1)).symm) a x hx

set_option maxHeartbeats 800000 in
/-- The actual ordinary size identities hold for the active colour even
though the following round uses the opposite endpoint for its projection. -/
theorem length_balance (i : ℕ) (v : F.Witness (V.beforeOrdinary i) u)
    (v' : F.Witness (V.choice i).chosen.next u)
    (bal : FixedSeed.balances F u v (V.choice i).chosen v') :
    let W := (V.choice i).data.weights
    (L).degree (V.run.y i) = (L).degree (V.run.ep i (colour i)) * W.m / ((W.m+W.n : ℕ) : ℝ) := by
  let := F.ambientSeed
  let Y := V.choice i
  let W := Y.data.weights
  have ho := V.length_at F _ v (2*i+1) (V.absoluteHalf_odd F i).symm
    (V.beforeOrdinary i).endpoint (V.run.ep i (colour i)) (Y.before.keep _).symm
  have hn := V.length_chosen F i v' (V.choice i).chosen.y (V.run.y i) (V.chosen_y i).symm
  have eq := bal.1
  have hpos : 0 < W.m + W.n := by have := W.m_large; omega
  apply (eq_div_iff (show ((W.m+W.n : ℕ) : ℝ) ≠ 0 by exact_mod_cast hpos.ne')).mpr
  rw [ho,hn]
  simpa only [geometricEndpoint,mul_comm] using eq

/-- The positive endpoint budget on the cumulative ring is exactly the
size lower bound required in the signed basis of the ordinary ring. -/
theorem chosen_endpoint_floor (i : ℕ) (v : F.Witness (V.choice i).chosen.next u)
    (h : 1 ≤ (L).degree (V.run.ep (i+1) (colour i))) :
    let := F.algebra (V.choice i).chosen.next
    let := F.faithful (V.choice i).chosen.next
    let : Algebra R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := F.algebra (V.choice i).chosen.next
    let : FaithfulSMul R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := F.faithful (V.choice i).chosen.next
    let : IsIntegrallyClosed (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := v.normal
    let : Module.Finite R (MixedCommonImage.Stage Ω (V.choice i).chosen.A) := v.finite
    1 ≤ sz (MixedCommonImage.Stage Ω (V.choice i).chosen.A)
      (MixedCommonImage.oldMap Ω (V.choice i).chosen.A (V.choice i).chosen.x) := by
  let := F.ambientSeed
  exact h.trans (V.length_chosen F i v (V.choice i).chosen.x
    (V.run.ep (i+1) (colour i)) (V.chosen_x i).symm).le

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History
