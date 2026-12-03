import HereditaryAtomicity.PrimeCounterexample.CurveUnionLength

/-! # Endpoint and ratio sizes on a scheduled curve union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample
variable {p : ℕ} [Fact p.Prime]

attribute [local instance] stageFunctionField
local instance : DecidableEq (RatFunc (ZMod p)) := Classical.decEq _

/-- The rational infinite place of an embedded affine stage. -/
abbrev Stage.Infinity (S : Stage (CurveSeed.Ring p) (CommonField p) p) :=
  OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)

private theorem rank_pos_real (k K : Type*) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] :
    (0 : ℝ) < Module.finrank k K := by exact_mod_cast Module.finrank_pos (R := k) (M := K)

theorem Stage.poleLength_pos (S : Stage (CurveSeed.Ring p) (CommonField p) p) (P : S.Infinity)
    (a : S.ring) (h : 0 < S.poleOrder P a) : 0 < S.poleLength.degree a := by
  have ha : a ≠ 0 := fun eq => by simp only [eq, Stage.poleOrder_zero, lt_self_iff_false] at h
  rw [S.poleLength_eq_log P a ha]
  exact div_pos (mul_pos (by norm_num) (by exact_mod_cast h)) (rank_pos_real (RatFunc (ZMod p)) (FractionRing S.ring))

private theorem rescale_balance {m n : ℕ} {a b : ℤ} (d : ℝ)
    (h : (m : ℤ) * a = (n : ℤ) * b) :
    (m : ℝ) * (8 * (a : ℝ) / d) = (n : ℝ) * (8 * (b : ℝ) / d) := by
  have hb : (m : ℝ) * a = (n : ℝ) * b := by exact_mod_cast h
  linear_combination (8 / d) * hb

private theorem degree_of_pole_balance (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : S.Infinity) (x y : S.ring) (hx : x ≠ 0) (hy : y ≠ 0) (m n : ℕ)
    (hb : (m : ℤ) * S.poleOrder P x = (n : ℤ) * S.poleOrder P y) :
    (m : ℝ) * S.poleLength.degree x = (n : ℝ) * S.poleLength.degree y := by
  rw [S.poleLength_eq_log P x hx, S.poleLength_eq_log P y hy]
  exact rescale_balance _ hb

private theorem ratio_of_balance {a x y : ℝ} {m n : ℕ} (h : a = x+y)
    (hb : (m : ℝ) * x = (n : ℝ) * y) (hn : 0 < m+n) :
    y = a * m / ((m+n : ℕ) : ℝ) := by
  apply (eq_div_iff (by exact_mod_cast hn.ne')).mpr
  push_cast
  rw [h]
  linear_combination -hb

variable {σ : Type*} {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p}
variable (T : Run view)

namespace Run

set_option maxHeartbeats 600000 in
/-- Positive pole orders of the actual ordinary ratios give a strict chain
of endpoint ideals in the union. -/
theorem strict_endpoint_chain_of_poles
    (P : ∀ i, (view (T.stage i)).Infinity)
    (h : ∀ i, 0 < (view (T.stage (i+1))).poleOrder (P (i+1)) (view (T.stage (i+1))).ratio) :
    StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain := by
  apply T.strict_endpoint_chain T.poleLength
  intro i
  let S := view (T.stage (i+1))
  exact lt_of_lt_of_eq (S.poleLength_pos (P (i+1)) S.ratio (h i))
    (T.poleLength_inclusion (i+1) S.ratio).symm

set_option maxHeartbeats 600000 in
/-- The two pole orders at the upper infinity determine the actual fraction
of size lost at this ordinary step. The same upper field degree occurs
in both sizes and cancels. -/
theorem ratio_size_of_pole_balance (i m n : ℕ) (hmn : 0 < m+n)
    (P : (view (T.stage (i+1))).Infinity)
    (hbalance : (m : ℤ) * (view (T.stage (i+1))).poleOrder P (view (T.stage (i+1))).endpoint =
      (n : ℤ) * (view (T.stage (i+1))).poleOrder P (view (T.stage (i+1))).ratio) :
    T.poleLength.degree (T.ratio i) =
      T.poleLength.degree (T.endpoint i) * m / ((m+n : ℕ) : ℝ) := by
  let S := view (T.stage (i+1))
  let x := S.endpoint
  let y := S.ratio
  have nonzero (j : ℕ) : T.endpoint j ≠ 0 := by
    intro h
    apply (view (T.stage j)).primitive 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val h).symm
  have hy : T.ratio i ≠ 0 := right_ne_zero_of_mul ((T.endpoint_eq_mul_ratio i).symm.trans_ne (nonzero i))
  have hx' : x ≠ 0 := fun h => nonzero (i+1) (congrArg (StageUnion.inclusion T.rings (i+1)) h)
  have hy' : y ≠ 0 := fun h => hy (congrArg (StageUnion.inclusion T.rings (i+1)) h)
  have sizes := T.poleLength.map_mul (T.endpoint (i+1)) (T.ratio i) (nonzero _) hy
  rw [← T.endpoint_eq_mul_ratio] at sizes
  apply ratio_of_balance sizes _ hmn
  have hxsize : T.poleLength.degree (T.endpoint (i+1)) = S.poleLength.degree x :=
    T.poleLength_inclusion (i+1) x
  have hysize : T.poleLength.degree (T.ratio i) = S.poleLength.degree y :=
    T.poleLength_inclusion (i+1) y
  rw [hxsize, hysize]
  exact degree_of_pole_balance S P x y hx' hy' m n hbalance

end Run

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
