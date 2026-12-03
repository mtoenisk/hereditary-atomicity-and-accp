import HereditaryAtomicity.PrimeCounterexample.CurveScheduledFloor
import HereditaryAtomicity.PrimeCounterexample.CurveUnionConstants
import HereditaryAtomicity.PrimeCounterexample.EndpointWeakACCP

/-! # Weak ACCP in the scheduled one-endpoint curve

Remove the greatest common power of a stage endpoint from a finite family.
Some residual survives at an endpoint zero and has bounded factorizations.
The endpoint itself factors into atoms because it is primitive and its own
scheduled repair, if needed, splits it into two surviving children.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

open CharTwoCounterexample Factorization

variable {p : ℕ} [Fact p.Prime] {σ : Type*}
  {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p} (T : Run view)

private theorem endpoint_ne_zero (i : ℕ) : T.endpoint i ≠ 0 := by
  intro h
  apply (view (T.stage i)).primitive 0
  rw [zero_pow (Fact.out : p.Prime).ne_zero]
  exact (congrArg Subtype.val h).symm

private theorem positive_endpoint_of_positive_ratio (i : ℕ)
    (ht : 0 < T.poleLength.degree (T.ratio i)) : 0 < T.poleLength.degree (T.endpoint i) := by
  have he := T.endpoint_ne_zero i
  have ht0 := right_ne_zero_of_mul ((T.endpoint_eq_mul_ratio i).symm.trans_ne he)
  rw [T.endpoint_eq_mul_ratio i, T.poleLength.map_mul _ _ (T.endpoint_ne_zero _) ht0]
  exact add_pos_of_nonneg_of_pos (T.poleLength.nonneg _ (T.endpoint_ne_zero _)) ht

local instance (i : ℕ) : FunctionField (ZMod p) (FractionRing (view (T.stage i)).ring) :=
  functionField_of_stage p (view (T.stage i))

variable [Algebra (ZMod p) T.domain]
variable (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring))
variable (hord : ∀ i, (view (T.prepared i)).LiftsEndpoint (view (T.stage (i+1))) (T.ordinary i).le)
variable (hzero : ∀ i (φ : (view (T.prepared i)).ring →+* AlgebraicClosure (ZMod p)),
  φ (view (T.prepared i)).endpoint = 0 →
    ∃ ψ : T.rings (i+1) →+* AlgebraicClosure (ZMod p),
      ψ.comp (Subalgebra.inclusion (T.ordinary i).le).toRingHom = φ ∧
      ψ (view (T.stage (i+1))).ratio = 0)
variable (ht : ∀ i, 0 < T.poleLength.degree (T.ratio i))
variable (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
  HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f)

include P hord hzero ht hsmall

/-- A surviving affine function has bounded factorizations in the actual union. -/
theorem bounded_of_survives {w : T.domain} (hw : T.Survives w) : HasBoundedFactorizations w := by
  have hw0 : w ≠ 0 := by
    obtain ⟨j, x, φ, rfl, _, h⟩ := hw
    exact (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr (fun hx => h (hx ▸ φ.map_zero))
  have hf := T.floor_of_survives_of_smallBlocks hord hzero T.poleLength ht hsmall hw 1
  rw [pow_one] at hf
  obtain ⟨δ, hδ, hfloor⟩ := hf
  apply hasBoundedFactorizations_of_realDegree T.poleLength.degree T.poleLength.map_unit
    T.poleLength.map_mul hw0 (min δ 1) (lt_min hδ zero_lt_one) (fun a ha _ => T.poleLength.nonneg a ha)
  intro a ha hd hnu
  by_cases hlt : T.poleLength.degree a < 1
  · apply (min_le_left ..).trans (hfloor a hd _ hlt)
    exact lt_of_le_of_ne (T.poleLength.nonneg _ ha) (fun h =>
      hnu ((T.isIntegral_of_poleLength_zero P _ h.symm).isUnit ha))
  · exact (min_le_right ..).trans (le_of_not_gt hlt)

variable (hrad : ∀ i, (Ideal.span {(view (T.stage i)).endpoint}).IsRadical)

include hrad

/-- Some member of a finite nonzero tuple has bounded factorizations after
dividing the entire tuple by one common power of its stage endpoint. -/
theorem exists_common_endpoint_bounded_residual (s : Finset T.domain) (hs : s.Nonempty)
    (hn : ∀ x ∈ s, x ≠ 0) :
    ∃ i n : ℕ, (∀ y ∈ s, T.endpoint i ^ n ∣ y) ∧
      ∃ x ∈ s, ∃ q : T.domain, x = T.endpoint i ^ n * q ∧ HasBoundedFactorizations q := by
  classical
  obtain ⟨i, hi⟩ := StageUnion.exists_stage T.rings s
  let inc := (StageUnion.inclusion T.rings i).toRingHom
  let A := inc.range
  let e : A := inc.rangeRestrict (view (T.stage i)).endpoint
  have he : (e : T.domain) = T.endpoint i := rfl
  have hmem (x : T.domain) (hx : x ∈ s) : x ∈ A := ⟨⟨x, hi x hx⟩, rfl⟩
  obtain ⟨n, hc, x, hx, q, heq, hnd⟩ := exists_common_endpoint_power T.poleLength A e
    (he ▸ T.endpoint_ne_zero i) (he ▸ T.positive_endpoint_of_positive_ratio i (ht i)) s hs hn hmem
  refine ⟨i,n, fun y hy => ?_, x,hx,q,heq, ?_⟩
  · obtain ⟨r, hr⟩ := hc y hy
    exact ⟨r, hr⟩
  · obtain ⟨a, ha⟩ := q.property
    have hnot : ¬ (view (T.stage i)).endpoint ∣ a := by
      rintro ⟨b, hb⟩
      apply hnd
      exact ⟨inc.rangeRestrict b, Subtype.ext (ha.symm.trans ((congrArg inc hb).trans (inc.map_mul ..)))⟩
    exact ha ▸ T.bounded_of_survives P hord hzero ht hsmall (T.survives_of_not_dvd i a (hrad i) hnot)

/-- An atomic scheduled curve with the local endpoint lifts and small-divisor
description satisfies weak ACCP. -/
theorem isWeakACCP_of_atomic_scheduled_smallBlocks (hat : IsAtomicDomain T.domain) :
    IsWeakACCP T.domain := by
  refine ⟨hat, fun s hs hn => ?_⟩
  obtain ⟨i,n,hc,x,hx,q,hq,hb⟩ := T.exists_common_endpoint_bounded_residual P hord hzero ht hsmall hrad s hs hn
  exact ⟨_,hc,x,hx,q,hq,hb.acc_dvdNotUnit⟩

variable (hseed : view (T.stage 0) = seedStage p)
variable (hrepair : ∀ i w, job view i (fun j => T.stage j) = some w →
  (view (T.stage i)).PresentedRepair (view (T.prepared i)) w)

include hseed hrepair

/-- Each stage endpoint has an atomic factorization, either by direct survival
or via the two survivors produced when the schedule serves that endpoint. -/
theorem endpoint_hasAtomicFactorization (i : ℕ) : HasAtomicFactorization (T.endpoint i) := by
  by_cases hs : T.Survives (T.endpoint i)
  · exact (T.bounded_of_survives P hord hzero ht hsmall hs).hasAtomicFactorization
  · let S := view (T.stage i)
    have hp := (primitive_iff_stage p S.ring S.endpoint).mp S.primitive
    obtain ⟨b,c,_,_,hbc,_,_,_,hb,hc⟩ := T.split_of_not_survives hord hseed hrad hrepair i S.endpoint hp hs
    change b * c = T.endpoint i at hbc
    rw [← hbc]
    exact (T.bounded_of_survives P hord hzero ht hsmall hb).hasAtomicFactorization.mul
      (T.bounded_of_survives P hord hzero ht hsmall hc).hasAtomicFactorization

/-- The one-endpoint tower is weak-ACCP using its local lifts, scheduled
repairs and small divisors. This proof also supplies atomicity of the union. -/
theorem isWeakACCP_of_scheduled_smallBlocks : IsWeakACCP T.domain := by
  apply T.isWeakACCP_of_atomic_scheduled_smallBlocks P hord hzero ht hsmall hrad
  intro x hx
  obtain ⟨i,n,_,a,ha,q,hq,hb⟩ := T.exists_common_endpoint_bounded_residual P hord hzero ht hsmall hrad
    {x} (Finset.singleton_nonempty _) (by simpa using hx)
  obtain rfl := Finset.mem_singleton.mp ha
  exact hq ▸ ((T.endpoint_hasAtomicFactorization P hord hzero ht hsmall hrad hseed hrepair i).pow n).mul
    hb.hasAtomicFactorization

/-- Adding geometric separation for the same tower gives hereditary atomicity
and the normal-subring classification, along with weak ACCP and the explicit
strict chain in the ambient domain. -/
theorem factorization_of_scheduled_curve [CharP T.domain p]
    [Algebra (ZMod p) (FractionRing T.domain)]
    (hsep : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock (ZMod p) R), BoundedRatioBlock.Ordered b →
      ∀ f g : T.domain →+* AlgebraicClosure (ZMod p),
        (∀ i, f ((b i).value T.ratio) = g ((b i).value T.ratio)) → f = g) :
    IsHereditarilyAtomic T.domain ∧ IsWeakACCP T.domain ∧ IsStronglyAtomicDomain T.domain ∧
      StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain ∧
      ∀ S : Subring T.domain, IsIntegrallyClosed S → IsWeakACCP S ∧
        (¬ WfDvdMonoid S → ∃ b : ℕ, S = (iterateFrobenius T.domain p b).range) := by
  have hweak := T.isWeakACCP_of_scheduled_smallBlocks P hord hzero ht hsmall hrad hseed hrepair
  obtain ⟨hchain, hbad⟩ := T.strict_endpoint_chain T.poleLength ht
  exact ⟨T.isHereditarilyAtomic_of_scheduled_smallBlocks hord hzero P hseed hrad hrepair ht hsmall hsep,
    hweak, hweak.isStronglyAtomicDomain, hchain, hbad, fun S _ =>
      T.normal_subrings_of_return p hweak (T.elementwise_return_of_separating_curve_blocks P ht hsmall hsep) S⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run
