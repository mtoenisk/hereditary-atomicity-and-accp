import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySeedRadical
import HereditaryAtomicity.PrimeCounterexample.CurveSeedPropagation
import HereditaryAtomicity.PrimeCounterexample.CurveUnionRatio

/-! # The birational subring of the fixed-field curve

Every ordinary round protects the closed points over the rational seed
zero. The reduced fibre therefore persists through the entire geometric
run, giving the explicit conductor and the bad pair in its birational
Frobenius subring.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

variable {p : ℕ} [Fact p.Prime]
variable (T : Run (fun s : GeometricStage p => s.1))

/-- The coordinate of the seed stays radical in this geometric union. -/
theorem geometric_seed_radical (hseed : (T.stage 0).1 = seedStage p) (hpre : T.prepared 0 = T.stage 0)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hrepair : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      (T.stage i).1.PresentedRepair (T.prepared i).1 w) : IsRadical (T.endpoint 0) := by
  have hr := (T.stage 0).2.radical
  rw [hseed] at hr
  apply T.radical_seed_of_protected_fibres hseed hpre hr hrepair
  intro i q hq hz
  exact (O i).seed_zero_radical q hz

local instance : CharP T.domain p := T.domain.val.toRingHom.charP Subtype.val_injective p

/-- For this very run, the normalization, conductor, factorization properties
and intrinsic bad pair all concern the same explicit subring. -/
theorem geometric_birational_witness (hseed : (T.stage 0).1 = seedStage p) (hpre : T.prepared 0 = T.stage 0)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hrepair : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      (T.stage i).1.PresentedRepair (T.prepared i).1 w)
    (hA : Factorization.IsHereditarilyAtomic T.domain) :
    let S := BirationalWitness.ring p T.endpoint
    IsFractionRing S (FractionRing T.domain) ∧ IsIntegralClosure T.domain S (FractionRing T.domain) ∧
      ringKrullDim S = 1 ∧ T.endpoint 0 ∉ S ∧
      (∀ w : T.domain, w ∈ BirationalWitness.endpointIdeal p T.endpoint ↔ ∀ a : T.domain, w*a ∈ S) ∧
      Factorization.IsHereditarilyAtomic S ∧ ¬ Factorization.IsStronglyAtomicDomain S ∧
      ¬ Factorization.IsWeakACCP S ∧ ¬ WfDvdMonoid S ∧
      ∃ x y : S, (x : T.domain) = T.endpoint 0 ^ p ∧ (y : T.domain) = T.endpoint 0 ^ (p+1) ∧
        BadResidualPair x y := by
  have hz : T.endpoint 0 ≠ 0 := by
    intro h
    apply (T.stage 0).1.primitive 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val h).symm
  have hrad := T.geometric_seed_radical hseed hpre O hrepair
  have hd (i : ℕ) : T.endpoint (i+1) ∣ T.endpoint i := ⟨T.ratio i,T.endpoint_eq_mul_ratio i⟩
  have hnu (i : ℕ) : ¬ IsUnit (T.ratio i) := by
    let u := T.stage (i+1)
    have hpole : 0 < u.1.poleOrder u.2.infinity u.1.ratio := by
      change 0 < (T.stage (i+1)).2.pole (T.stage (i+1)).1.ratio
      rw [(O i).ratioPole]
      exact mul_pos (Int.natCast_pos.mpr (O i).equation.m_pos) (T.prepared i).2.positive
    have hsize := u.1.poleLength_pos u.2.infinity u.1.ratio hpole
    exact fun hu => hsize.ne' ((T.poleLength_inclusion (i+1) u.1.ratio).symm.trans (T.poleLength.map_unit _ hu))
  have hens (i : ℕ) : ¬ IsUnit (T.endpoint i) := by
    let s := T.stage i
    have hsize := s.1.poleLength_pos s.2.infinity s.1.endpoint s.2.positive
    exact fun hu => hsize.ne' ((T.poleLength_inclusion i s.1.endpoint).symm.trans (T.poleLength.map_unit _ hu))
  have : Algebra.IsIntegral (CurveSeed.Ring p) T.domain := T.integral
  have hinj : Function.Injective (algebraMap (CurveSeed.Ring p) T.domain) :=
    fun _ _ h => seedMap_injective p (congrArg Subtype.val h)
  have hdim := CharTwoCounterexample.StageUnion.polynomialIntegral_ringKrullDim_eq_one (ZMod p) T.domain hinj
  have := T.normal
  obtain ⟨ha,hs,hw⟩ := BirationalWitness.factorization_properties p T.endpoint hA T.ratio
    T.endpoint_eq_mul_ratio hnu hz hrad
  exact ⟨BirationalWitness.birational p T.endpoint hz, BirationalWitness.normalization p T.endpoint,
    (BirationalWitness.dimension p T.endpoint).trans hdim, BirationalWitness.seed_not_mem p T.endpoint hd hz hrad hens,
    BirationalWitness.mem_ideal_iff_mul_mem p T.endpoint hd hz hrad,
    ha, hs, hw, fun h => hw (Factorization.isWeakACCP_of_wfDvdMonoid h),
    BirationalWitness.seed_bad_pair p T.endpoint T.ratio T.endpoint_eq_mul_ratio hnu hz hrad⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run
