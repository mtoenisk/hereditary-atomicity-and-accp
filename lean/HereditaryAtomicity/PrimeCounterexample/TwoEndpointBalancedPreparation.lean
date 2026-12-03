import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSchedule

/-! # Actual balanced preparation of either colour in a mixed stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open CharTwoCounterexample MixedDivisorDegree MixedPrincipalSize MixedInfinityNorm BalancedCover
attribute [local instance] FractionRing.liftAlgebra

variable {Ω ι k : Type} [Field Ω] [IsAlgClosed Ω] [Field k] [Finite ι] [Nonempty ι]
    (F : Type*) [Field F] [IsAlgClosed F] (A : Stage Ω) [IsIntegrallyClosed A.ring]
    [Algebra (Seed ι k) A.ring] [Module.Finite (Seed ι k) A.ring] [FaithfulSMul (Seed ι k) A.ring]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A.ring)]

/-- Every primitive input served by the scheduler gives an embedded balanced
preparation for all sufficiently large auxiliary primes. The normal model,
its valuation gap and both children refer to the same polynomial cover. -/
theorem eventually_balanced_preparation (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A.ring)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A.ring, q = Q)
    (x : Ω) (hx : Eligible p A (size (ι := ι) (k := k) A.ring) x) :
    ∃ w : A.ring, (w : Ω) = x ∧ ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      let m := p*L-n
      let C := FactorCover.Ring w m n
      MixedBalanced.NormalStep (ι := ι) (k := k) A.ring w p L ∧
        ∃ (g : C →+* Ω) (B : Stage Ω), Function.Injective g ∧ g.comp (algebraMap A.ring C) = A.ring.subtype ∧
          B.ring = g.range ∧ ∃ h : Preparation A B, (Subring.inclusion h.le).Finite ∧ Children F p A B h.le x := by
  obtain ⟨w,hw,hbig,hprim⟩ := hx
  have hpA : ∀ a : A.ring, a^p ≠ w := by
    intro a ha
    exact hprim (algebraMap _ _ a) ((map_pow _ _ _).symm.trans (congrArg (algebraMap _ _) ha))
  obtain ⟨N,hN⟩ := MixedBalanced.eventually_embedded_normalStep A.ring A.ring.subtype Subtype.val_injective
    p Q hq w hpA (by linarith)
  refine ⟨w,hw,max 7 N,fun L hL hl => ?_⟩
  obtain ⟨hnorm,g,hg,hbase,_,_,_⟩ := hN L (by omega) hl
  obtain ⟨hc,hh,ht,_⟩ := smallExponent_spec hp.out hl (by omega : 6 < L)
  let n := smallExponent p L
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  have hsum : p*L-n+n=p*L := by omega
  have hd : p ∣ p*L-n+n := by rw [hsum]; exact dvd_mul_right p L
  have hpm : ¬p ∣ p*L-n := fun h => hp.out.coprime_iff_not_dvd.mp
    (Nat.coprime_mul_iff_left.mp hc).1 ((Nat.dvd_add_right h).mp hd)
  obtain ⟨h,hchild⟩ := balanced_image_children (F := F) A w p (m := p*L-n) (n := n)
    (by omega) (by omega) hpm hd g hg hbase
  let C := FactorCover.Ring w (p*L-n) n
  let j := algebraMap A.ring C
  let : Module.Finite A.ring C := FactorCover.finite w (p*L-n) n (by omega) (by omega)
  have hfin : (g.rangeRestrict.comp j).Finite := (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp
    (RingHom.finite_algebraMap.mpr inferInstance)
  have eq : Subring.inclusion h.le = g.rangeRestrict.comp j := RingHom.ext fun z =>
    Subtype.ext (RingHom.congr_fun hbase z).symm
  exact ⟨hnorm,g,_,hg,hbase,rfl,h,eq ▸ hfin,hw ▸ hchild⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
