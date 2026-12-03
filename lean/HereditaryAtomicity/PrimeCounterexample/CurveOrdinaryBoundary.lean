import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.CharTwoCounterexample.InfinityTower

/-!
# The rational place at infinity in the upper function field

The relative ramification index is calculated in the normalization in the
specified upper field containing the ordinary coordinates. Full relative
index carries the old rational infinity to the unique rational infinity of
this field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation CharTwoCounterexample FunctionField FunctionField.Chart
open scoped WithZero Polynomial RatFunc

variable {k K L : Type*} [Field k] [Field K] [Field L]
variable [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L] [IsScalarTower k⟮X⟯ K L]
variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
variable [Algebra.IsSeparable k⟮X⟯ K] [Algebra k K] [IsScalarTower k k[X] K]
variable [Algebra k[X] L] [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L]
variable [Algebra.IsSeparable k⟮X⟯ L] [Algebra k L] [IsScalarTower k k[X] L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
local instance : DecidableEq k⟮X⟯ := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
/-- A degree-m+n field containing the ordinary coordinates has a unique
rational infinity. This applies directly to a fraction field of the realized
affine presentation. -/
theorem rationalInfinity_of_ordinary_coordinates (P : OnePole.RationalInfinity k K)
    {e : K} {F : K[X]} {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (hP : 0 < (P.point.valuation K e).log) (hprime : (m+n).Prime)
    (hbound : m * (P.point.valuation K e).log.natAbs < m+n)
    (hside : OrdinaryInfinity.CoefficientSide (P.point.valuation K) e 0 F m n)
    {x y : L} (hxy : x*y = algebraMap K L e)
    (hrel : x^m + y^n + F.aeval y = 0) (hd : Module.finrank K L = m+n) :
    Nonempty (OnePole.RationalInfinity k L) := by
  let v := P.point.valuation K
  let : Algebra (infiniteIntegers k K) L := InfinityTower.relativeAlgebra k K L
  have htower := IsScalarTower.of_algebraMap_eq (R := (infiniteIntegers k K)) (S := K) (A := L) fun _ => rfl
  have hinj : Function.Injective (algebraMap (infiniteIntegers k K) L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective (infiniteIntegers k K) K)
  have : FaithfulSMul (infiniteIntegers k K) (integralClosure (infiniteIntegers k K) L) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ h => hinj (congrArg Subtype.val h)
  have he : e ≠ 0 := fun h => by simp [h] at hP
  have hcop := OrdinaryInfinity.coprime_constant_pole_of_prime v hprime hm
    (Int.natAbs_pos.mpr hP.ne') hbound
  have hcop' : (m+n).Coprime (v (-(e^m))).log.natAbs := by simpa using hcop
  have ht : aeval y (ratioEliminant e 0 F m n) = 0 :=
    aeval_ratioEliminant e 0 F hxy (by simpa using hrel)
  have hpos : 0 < v (-(e^m)) := pos_iff_ne_zero.mpr (by simp [he])
  have hs : ∀ b ∈ (F - C 0).support,
      v ((F-C 0).coeff b) ^ (m+n) < v (-(e^m)) ^ (m+n-(m+b)) := by
    intro b hb
    have hbn := (le_natDegree_of_mem_supp b hb).trans_lt
      ((natDegree_sub_C (p := F)) ▸ hF)
    rw [v.map_neg]
    apply OrdinaryInfinity.strict_interior_of_primitive_side (by omega) (by omega) hcop
    simpa only [show m+n-(m+b) = n-b by omega] using hside b hb
  obtain ⟨q, hram, _, _⟩ := (OrdinaryCover.normalization_place_of_single_side P.point
    (F-C 0).support (F-C 0).coeff (fun b => m+b) hpos hcop'
    (fun b hb => Nat.add_lt_add_left ((le_natDegree_of_mem_supp b hb).trans_lt
      ((natDegree_sub_C (p := F)) ▸ hF)) m) hs (OrdinaryInfinity.root_equation ht)).2 hd.le
  exact ⟨InfinityTower.rationalInfinityOfRelativeFullIndex k K L P q.val q.property.1
    (Ideal.ne_bot_of_liesOver_of_ne_bot P.point.ne_bot q.val) q.property.2 (hram.trans hd.symm)⟩

omit [Algebra k K] [IsScalarTower k k[X] K] [Algebra k L] [IsScalarTower k k[X] L] in
/-- Restriction of the normalized upper valuation to the old field is its
relative-degree power. -/
theorem valuation_of_rationalInfinity_algebraMap (P : OnePole.RationalInfinity k K)
    (Q : OnePole.RationalInfinity k L) (a : K) :
    Q.point.valuation L (algebraMap K L a) = P.point.valuation K a ^ Module.finrank K L := by
  by_cases ha : a = 0
  · simp [ha, Module.finrank_pos (R := K) (M := L) |>.ne']
  let z := Units.mk0 a ha
  let w := Units.map (algebraMap K L).toMonoidHom z
  have h₁ := OnePole.log_valuation_infty_eq_normDegree k K P z
  have h₂ := OnePole.log_valuation_infty_eq_normDegree k L Q w
  change (P.point.valuation K a).log = (Algebra.norm k⟮X⟯ a).intDegree at h₁
  change (Q.point.valuation L (algebraMap K L a)).log =
    (Algebra.norm k⟮X⟯ (algebraMap K L a)).intDegree at h₂
  rw [OnePole.intDegree_norm_algebraMap, ← h₁] at h₂
  have hlog : (Q.point.valuation L (algebraMap K L a)).log =
      (P.point.valuation K a ^ Module.finrank K L).log := by
    simpa only [WithZero.log_pow, Int.nsmul_eq_mul] using h₂
  have hn : Q.point.valuation L (algebraMap K L a) ≠ 0 := by simp [ha]
  have hm : P.point.valuation K a ^ Module.finrank K L ≠ 0 := by simp [ha]
  simpa only [WithZero.exp_log hn, WithZero.exp_log hm] using congrArg WithZero.exp hlog

omit [Algebra k K] [IsScalarTower k k[X] K] [Algebra k L] [IsScalarTower k k[X] L] in
/-- The actual integer pole orders of the next endpoint and ratio at the
new rational infinity are exact multiples of the old endpoint pole. -/
theorem coordinate_poles_at_rationalInfinity (P : OnePole.RationalInfinity k K)
    (Q : OnePole.RationalInfinity k L) {e : K} {F : K[X]} {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (hP : 0 < (P.point.valuation K e).log)
    (hprime : (m+n).Prime) (hbound : m * (P.point.valuation K e).log.natAbs < m+n)
    (hside : OrdinaryInfinity.CoefficientSide (P.point.valuation K) e 0 F m n)
    {x y : L} (hxy : x*y = algebraMap K L e) (hrel : x^m + y^n + F.aeval y = 0)
    (hd : Module.finrank K L = m+n) :
    (Q.point.valuation L x).log = n * (P.point.valuation K e).log ∧
    (Q.point.valuation L y).log = m * (P.point.valuation K e).log := by
  let v := P.point.valuation K
  let u := Q.point.valuation L
  have he : e ≠ 0 := fun h => by simp [h] at hP
  have hbase : ∀ a : K, u (algebraMap K L a) = v a ^ (m+n) :=
    fun a => hd ▸ valuation_of_rationalInfinity_algebraMap P Q a
  have hcop := OrdinaryInfinity.coprime_constant_pole_of_prime v hprime hm
    (Int.natAbs_pos.mpr hP.ne') hbound
  obtain ⟨hy,hx⟩ := OrdinaryInfinity.coordinate_values v u hprime.pos hbase hm hF he hcop hside hxy
    (by simpa using hrel)
  have calcLog {t : L} {a : ℕ} (h : u t ^ (m+n) = u (algebraMap K L e) ^ a) :
      (u t).log = a * (v e).log := by
    rw [hbase, ← pow_mul, Nat.mul_comm, pow_mul] at h
    have heq := congrArg WithZero.log (pow_left_inj₀ zero_le zero_le hprime.ne_zero |>.mp h)
    simpa only [WithZero.log_pow, Int.nsmul_eq_mul] using heq
  exact ⟨calcLog hx, calcLog hy⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
