import HereditaryAtomicity.CharTwoCounterexample.FactorBranch
import HereditaryAtomicity.CharTwoCounterexample.OnePole

/-!
# Sharp pole sizes on a one-pole factorization chart

The normalized additive order of the upper field is measured in discrete units
of the old field. Reversing its sign and dividing by the old field degree gives
the stage-independent pole size defined by the field norm.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.FactorChartSize

noncomputable section

open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc

variable (k K E : Type*) [Field k] [Field K] [Field E]
  [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ E]
  [Algebra k[X] E] [IsScalarTower k[X] k⟮X⟯ E] [_root_.FunctionField k E]
  [Algebra.IsSeparable k⟮X⟯ E] [Algebra k E] [IsScalarTower k k[X] E]

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

/-- A greatest additive order on a nonzero locus gives the least normalized
pole size on the same locus, attained at the same element. -/
theorem isLeast_poleSize_of_isGreatest_order {E : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) (size : E → ℚ) {s : Set E}
    {d r : ℚ} (hd : 0 < d) (hs : ∀ x ∈ s, x ≠ 0)
    (hnorm : ∀ x, x ≠ 0 → w x = ↑(-size x * d))
    (h : IsGreatest (w '' s) (↑r : WithTop ℚ)) :
    IsLeast (size '' s) (-r / d) := by
  obtain ⟨⟨x, hx, hxr⟩, hmax⟩ := h
  have hr : -size x * d = r := WithTop.coe_inj.mp ((hnorm x (hs x hx)).symm.trans hxr)
  refine ⟨⟨x, hx, (eq_div_iff hd.ne').mpr (by linarith)⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hle := hmax (show w y ∈ w '' s from ⟨y, hy, rfl⟩)
  rw [hnorm y (hs y hy), WithTop.coe_le_coe] at hle
  exact (div_le_iff₀ hd).mpr (by linarith)

private def multiplyDegree (d : ℕ) : ℚ →+ ℚ where
  toFun x := x * d
  map_zero' := zero_mul _
  map_add' x y := add_mul x y _

/-- The order at the upper infinite prime, in discrete units of the old field. -/
def relativeOrder (Q : OnePole.RationalInfinity k E) : AddValuation E (WithTop ℚ) :=
  (FactorCover.normalizedBranchOrder (inftyValuationSubring k) E Q.point).map
    (multiplyDegree (Module.finrank k⟮X⟯ K)).withTopMap rfl
    (Monotone.withTop_map (by
      intro a b hab
      exact mul_le_mul_of_nonneg_right hab (by positivity)))

/-- Pole size is the negative of the relative order divided by the old degree. -/
theorem relativeOrder_apply (Q : OnePole.RationalInfinity k E) {x : E} (hx : x ≠ 0) :
    relativeOrder k K E Q x =
      (↑(-OnePole.poleSize k E x * Module.finrank k⟮X⟯ K) : WithTop ℚ) := by
  have hlog := OnePole.log_valuation_infty_eq_normDegree k E Q (Units.mk0 x hx)
  change WithZero.log (Q.point.valuation E x) = (Algebra.norm k⟮X⟯ x).intDegree at hlog
  have hidx := OnePole.ramificationIdx_eq_finrank k E Q
  change Q.point.asIdeal.ramificationIdx (inftyValuationSubring k) = _ at hidx
  change WithTop.map (multiplyDegree (Module.finrank k⟮X⟯ K))
    (FactorCover.normalizedBranchOrder (inftyValuationSubring k) E Q.point x) = _
  rw [FactorCover.normalizedBranchOrder_apply Q.point hx, hidx, hlog]
  change (↑((-((Algebra.norm k⟮X⟯ x).intDegree : ℚ) / Module.finrank k⟮X⟯ E) * _) : WithTop ℚ) = _
  simp only [OnePole.poleSize, neg_div]

/-- The global pole sizes of the coordinates on a one-pole chart. -/
theorem coordinate_poleSizes (Q : OnePole.RationalInfinity k E) {b c : E} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hrel : b^m + c^n = 1)
    (hp : 0 < OnePole.poleSize k E (b*c)) :
    OnePole.poleSize k E b = (n : ℚ) * OnePole.poleSize k E (b*c) / (m+n) ∧
    OnePole.poleSize k E c = (m : ℚ) * OnePole.poleSize k E (b*c) / (m+n) := by
  have hbc : b*c ≠ 0 := by
    intro h
    simp [h, OnePole.poleSize, Algebra.norm_zero] at hp
  let w := relativeOrder k k⟮X⟯ E Q
  have hw (x : E) (hx : x ≠ 0) : w x = ↑(-OnePole.poleSize k E x) := by
    simpa using relativeOrder_apply k k⟮X⟯ E Q hx
  obtain ⟨hb,hc⟩ := FactorCover.factor_orders w hm hn hrel (neg_lt_zero.mpr hp) (hw _ hbc)
  rw [hw _ (left_ne_zero_of_mul hbc), WithTop.coe_inj] at hb
  rw [hw _ (right_ne_zero_of_mul hbc), WithTop.coe_inj] at hc
  constructor
  · simpa [neg_div] using congrArg Neg.neg hb
  · simpa [neg_div] using congrArg Neg.neg hc

/-- Both children have positive size less than two thirds of the parent's size. -/
theorem coordinate_poleSizes_shrink (Q : OnePole.RationalInfinity k E) {b c : E} {L : ℕ}
    (hL : 6 < L) (hrel : b^(L-2) + c^(L+2) = 1) (hs : 0 < OnePole.poleSize k E (b*c)) :
    0 < OnePole.poleSize k E b ∧ 0 < OnePole.poleSize k E c ∧
      OnePole.poleSize k E b < (2/3) * OnePole.poleSize k E (b*c) ∧
      OnePole.poleSize k E c < (2/3) * OnePole.poleSize k E (b*c) := by
  obtain ⟨hb,hc⟩ := coordinate_poleSizes k E Q (by omega) (by omega) hrel hs
  rw [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_add, Nat.cast_ofNat] at hb hc
  have hl : 6 < (L : ℚ) := by exact_mod_cast hL
  have hden : 0 < (L : ℚ) - 2 + (L + 2) := by linarith
  have hlo : 0 < (L : ℚ) - 2 := by linarith
  have hhi : 0 < (L : ℚ) + 2 := by linarith
  rw [hb, hc]
  refine ⟨div_pos (mul_pos hhi hs) hden, div_pos (mul_pos hlo hs) hden, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    nlinarith only [mul_pos (sub_pos.mpr hl) hs]
  · apply (div_lt_iff₀ hden).mpr
    nlinarith only [mul_pos hhi hs, hs]


section Degree
variable [FiniteDimensional k⟮X⟯ K]

/-- A greatest order on an upper chart gives the attained least global pole size. -/
theorem isLeast_poleSize (Q : OnePole.RationalInfinity k E) {s : Set E} {r : ℚ}
    (hs : ∀ x ∈ s, x ≠ 0)
    (h : IsGreatest (relativeOrder k K E Q '' s) (↑r : WithTop ℚ)) :
    IsLeast (OnePole.poleSize k E '' s) (-r / Module.finrank k⟮X⟯ K) :=
  isLeast_poleSize_of_isGreatest_order _ _ (by exact_mod_cast Module.finrank_pos)
    hs (fun _ => relativeOrder_apply k K E Q) h

end Degree

variable [Algebra K E] [IsScalarTower k⟮X⟯ K E] [FiniteDimensional K E]

section Finite
variable [FiniteDimensional k⟮X⟯ K]

/-- Old field elements have their old integer norm degree as negative order. -/
theorem relativeOrder_algebraMap (Q : OnePole.RationalInfinity k E) {x : K} (hx : x ≠ 0) :
    relativeOrder k K E Q (algebraMap K E x) =
      (↑((-((Algebra.norm k⟮X⟯ x).intDegree) : ℤ) : ℚ) : WithTop ℚ) := by
  rw [relativeOrder_apply k K E Q ((map_ne_zero (algebraMap K E)).mpr hx),
    OnePole.poleSize_algebraMap k K E]
  have hdeg : (Module.finrank k⟮X⟯ K : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp [OnePole.poleSize, hdeg]

/-- The odd branch attains the least new global pole size on the presented affine ring. -/
theorem odd_least_poleSize {A : Type*} [CommRing A] [Algebra A K] [Algebra A E]
    [IsScalarTower A K E] (Q : OnePole.RationalInfinity k E)
    (haff : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ OnePole.poleSize k K (algebraMap A K a))
    (f : A) (L H : ℕ) (hp : L.Prime) (hL : 3 < L) (hH : H < L) (hodd : Odd H)
    (φ : FactorCover.Ring f (L-2) (L+2) →ₐ[A] E)
    (hf : (Algebra.norm k⟮X⟯ (algebraMap A K f)).intDegree = (H : ℤ)) :
    IsLeast (OnePole.poleSize k E '' (Set.range φ \ Set.range (algebraMap A E)))
      (((L : ℚ)-2) * OnePole.poleSize k K (algebraMap A K f) / (2 * L)) := by
  let w := relativeOrder k K E Q
  have hd : (0 : ℚ) < Module.finrank k⟮X⟯ K := by exact_mod_cast Module.finrank_pos
  have hf0 : algebraMap A K f ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero, RatFunc.intDegree_zero] at hf
    have := hodd.pos
    omega
  have hold : ∀ a : K, a ≠ 0 → ∃ z : ℤ, w (algebraMap K E a) = ↑(z : ℚ) :=
    fun a ha => ⟨_, relativeOrder_algebraMap k K E Q ha⟩
  have ha : ∀ a : A, algebraMap A E a ≠ 0 → w (algebraMap A E a) ≤ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply A K E] at ha ⊢
    rw [show w _ = _ from relativeOrder_apply k K E Q ha, OnePole.poleSize_algebraMap k K E,
      ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (haff a (map_ne_zero _ |>.mp ha))) hd.le
  have hwf : w (algebraMap A E f) = ↑(-(H : ℚ)) := by
    rw [IsScalarTower.algebraMap_apply A K E, show w _ = _ from relativeOrder_algebraMap k K E Q hf0, hf]
    norm_cast
  have hg := FactorCover.odd_prime_greatest_new_order w hold ha f L H hp hL hH hodd φ hwf
  have hs := isLeast_poleSize k K E Q (fun x hx h0 => hx.2 ⟨0, (map_zero _).trans h0.symm⟩) hg
  convert hs using 1
  rw [OnePole.poleSize, hf]
  push_cast
  ring


end Finite

variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- The relative order takes every old finite order to the same rational number. -/
theorem relativeOrder_restrict (P : OnePole.RationalInfinity k K) (Q : OnePole.RationalInfinity k E)
    (x : K) (d : ℤ)
    (hx : AffinePerfection.integerAdditiveOrder (P.point.valuation K) x = (↑d : WithTop ℤ)) :
    relativeOrder k K E Q (algebraMap K E x) = (↑(d : ℚ) : WithTop ℚ) := by
  classical
  have hx0 : x ≠ 0 := (AffinePerfection.integerAdditiveOrder _).ne_top_iff.mp
    (hx.symm ▸ WithTop.coe_ne_top)
  change (if x = 0 then (⊤ : WithTop ℤ) else _) = _ at hx
  rw [ite_eq_right hx0, WithTop.coe_inj] at hx
  have hlog := OnePole.log_valuation_infty_eq_normDegree k K P (Units.mk0 x hx0)
  change WithZero.log (P.point.valuation K x) = (Algebra.norm k⟮X⟯ x).intDegree at hlog
  rw [relativeOrder_algebraMap k K E Q hx0]
  exact congrArg (fun z : ℤ => (↑(z : ℚ) : WithTop ℚ)) ((congrArg Neg.neg hlog).symm.trans hx)


end

/-- At a large split the sharp minimum places every function of size less than
one in the old affine ring. This applies to either parity of the old pole order. -/
theorem mem_old_of_small {F : Type*} (size : F → ℚ) {old upper : Set F} {L : ℕ} {s : ℚ}
    (hL : 6 < L) (hs : 11/2 ≤ s)
    (hmin : IsLeast (size '' (upper \ old)) (((L : ℚ)-2)*s / (2*L)))
    {x : F} (hx : x ∈ upper) (hsmall : size x < 1) : x ∈ old := by
  by_contra h
  have hl : 6 < (L : ℚ) := by exact_mod_cast hL
  have hden : 0 < 2 * (L : ℚ) := by linarith
  have hbound := hmin.2 (show size x ∈ size '' (upper \ old) from ⟨x, ⟨hx,h⟩, rfl⟩)
  have ht : 1 ≤ ((L : ℚ)-2)*s / (2*L) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hl, mul_nonneg (show 0 ≤ (L : ℚ) - 2 by linarith) (sub_nonneg.mpr hs)]
  exact hsmall.not_ge (ht.trans hbound)

end HereditaryAtomicity.CharTwoCounterexample.FactorChartSize
