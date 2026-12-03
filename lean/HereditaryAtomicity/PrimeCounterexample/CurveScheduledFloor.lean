import HereditaryAtomicity.PrimeCounterexample.CurveScheduledSurvival
import HereditaryAtomicity.PrimeCounterexample.CurveUnionLength
import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.CurveAffineProjection

/-! # Hereditary atomicity of a scheduled one-point curve from its small divisors

The bounded ratio blocks used for Frobenius return also give a floor for
every surviving power. A geometric endpoint point excludes every sufficiently
late ratio, and only finitely many earlier positive ratio sizes remain.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

open CharTwoCounterexample
open scoped WithZero

variable {p : ℕ} [Fact p.Prime] {σ : Type*}
  {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p} (T : Run view)

variable (hord : ∀ i, (view (T.prepared i)).LiftsEndpoint (view (T.stage (i+1))) (T.ordinary i).le)
variable (hzero : ∀ i (φ : (view (T.prepared i)).ring →+* AlgebraicClosure (ZMod p)),
  φ (view (T.prepared i)).endpoint = 0 →
    ∃ ψ : T.rings (i+1) →+* AlgebraicClosure (ZMod p),
      ψ.comp (Subalgebra.inclusion (T.ordinary i).le).toRingHom = φ ∧
      ψ (view (T.stage (i+1))).ratio = 0)
include hord hzero

/-- Every nonnegative power of a survivor has a divisor floor as soon as
the positive-size dividends have bounded small-divisor blocks. -/
theorem floor_of_survives_of_smallBlocks [Algebra (ZMod p) T.domain]
    (L : NonnegativeAdditiveLength T.domain) (ht : ∀ i, 0 < L.degree (T.ratio i))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < L.degree f → HasSmallBlockDivisors L (ZMod p) T.ratio f)
    {w : T.domain} (hw : T.Survives w) (n : ℕ) : HasDivisorFloor L (w^n) := by
  have hw0 : w ≠ 0 := by
    obtain ⟨j, x, φ, rfl, _, hx⟩ := hw
    exact (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr
      (fun h => hx (h ▸ φ.map_zero))
  have hpow := pow_ne_zero n hw0
  by_cases hpos : 0 < L.degree (w^n)
  · obtain ⟨j, hj⟩ := T.eventually_not_dvd_powers_of_survives hord hzero hw
    exact hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L T.ratio ht hpow
      (hsmall _ hpow hpos) ⟨j, fun i hi => hj i hi n⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro d ⟨c, hc⟩ hd _
    obtain ⟨hd0, hc0⟩ := mul_ne_zero_iff.mp (hc ▸ hpow)
    exact (hpos (by rw [hc, L.map_mul d c hd0 hc0]; linarith [L.nonneg c hc0])).elim

local instance (i : ℕ) : FunctionField (ZMod p) (FractionRing (view (T.stage i)).ring) :=
  functionField_of_stage p (view (T.stage i))

omit hord hzero in
/-- A finite stage containing the first block is finite over the polynomial
ring it generates. The entire union is integral over that ring, so separation
of ordered blocks gives elementwise Frobenius return. -/
theorem elementwise_return_of_separating_curve_blocks
    [CharP T.domain p] [α : Algebra (ZMod p) T.domain]
    (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring))
    (ht : ∀ i, 0 < T.poleLength.degree (T.ratio i))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
      HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f)
    (hsep : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock (ZMod p) R), BoundedRatioBlock.Ordered b →
      ∀ f g : T.domain →+* AlgebraicClosure (ZMod p),
        (∀ i, f ((b i).value T.ratio) = g ((b i).value T.ratio)) → f = g)
    (S : Subring T.domain) (hS : ¬ WfDvdMonoid S) (v : T.domain) :
    ∃ a : ℕ, v^(p^a) ∈ S := by
  apply elementwise_return_of_ordered_blocks p T.poleLength T.ratio
    (fun x _ => T.isIntegral_of_poleLength_zero P x) ht hsmall _ hsep S hS v
  intro R b _
  have hA (i : ℕ) : Algebra.IsIntegral (CurveSeed.Ring p) (T.rings i) := by
    let : Module.Finite (CurveSeed.Ring p) (T.rings i) := (view (T.stage i)).finite
    infer_instance
  have hne (i : ℕ) : T.endpoint i ≠ 0 := by
    intro h
    apply (view (T.stage i)).primitive 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val h).symm
  let : Algebra (ZMod p) (CommonField p) :=
    ((algebraMap (CurveSeed.Ring p) (CommonField p)).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := CurveSeed.Ring p) (A := CommonField p)
    (Subsingleton.elim _ _)
  let (i : ℕ) : FunctionField (ZMod p) (FractionRing (T.rings i)) :=
    functionField_of_stage p (view (T.stage i))
  refine ⟨1, ?_⟩
  rw [show α = T.domain.algebra' from Subsingleton.elim _ _]
  apply CurveAffineProjection.integral_first_block_of_rational_tower p T.rings hA P T.ratio b
  intro i _
  exact ⟨right_ne_zero_of_mul ((T.endpoint_eq_mul_ratio i).symm.trans_ne (hne i)),
    fun h => (ht i).ne' (T.poleLength.map_unit _ h)⟩

/-- Using actual rational infinities removes the abstract pole and degree-zero
hypotheses of the one-split criterion. The same small-divisor estimate supplies
both the floors for the original root or its two children and Frobenius return
from separated ordered blocks. -/
theorem isHereditarilyAtomic_of_scheduled_smallBlocks
    [CharP T.domain p] [Algebra (ZMod p) T.domain]
    (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring))
    (hseed : view (T.stage 0) = seedStage p)
    (hrad : ∀ i, (Ideal.span {(view (T.stage i)).endpoint}).IsRadical)
    (hrepair : ∀ i w, job view i (fun j => T.stage j) = some w →
      (view (T.stage i)).PresentedRepair (view (T.prepared i)) w)
    (ht : ∀ i, 0 < T.poleLength.degree (T.ratio i))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
      HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f)
    (hsep : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock (ZMod p) R), BoundedRatioBlock.Ordered b →
      ∀ f g : T.domain →+* AlgebraicClosure (ZMod p),
        (∀ i, f ((b i).value T.ratio) = g ((b i).value T.ratio)) → f = g) :
    Factorization.IsHereditarilyAtomic T.domain := by
  apply T.isHereditarilyAtomic_of_surviving_floors hord hseed hrad hrepair T.poleLength
    (fun x _ => T.isIntegral_of_poleLength_zero P x)
    (fun i => (P i).point.valuation (FractionRing (view (T.stage i)).ring)) _
    (fun _ hw a => T.floor_of_survives_of_smallBlocks hord hzero T.poleLength ht hsmall hw (p^a))
    (T.elementwise_return_of_separating_curve_blocks P ht hsmall hsep)
  intro i x hx
  let S := view (T.stage i)
  let inc := StageUnion.inclusion T.rings i
  have hz : inc x ≠ 0 := fun h => hx (h ▸ isIntegral_zero)
  have hxn : x ≠ 0 := fun h => hz (h ▸ inc.map_zero)
  have hpos : 0 < T.poleLength.degree (inc x) :=
    lt_of_le_of_ne (T.poleLength.nonneg _ hz)
      (fun h => hx (T.isIntegral_of_poleLength_zero P _ h.symm))
  rw [T.poleLength_inclusion, S.poleLength_eq_log (P i) x hxn] at hpos
  by_contra! h
  have hlog : ((P i).point.valuation (FractionRing S.ring) (algebraMap S.ring _ x)).log ≤ 0 := h
  exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by exact_mod_cast hlog)) (by positivity))

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run
