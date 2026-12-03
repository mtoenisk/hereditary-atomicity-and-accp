import HereditaryAtomicity.PrimeCounterexample.CurveBalancedCurveGap
import HereditaryAtomicity.CharTwoCounterexample.InfinityTower
import HereditaryAtomicity.CharTwoCounterexample.FactorChartSize

/-! # Reading a sharp branch bound in the absolute norm size -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc

variable {k K E A : Type} [Field k] [Field K] [Field E] [CommRing A] [Algebra A K]
    [Algebra A E] [Algebra K E] [IsScalarTower A K E]
    [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ E] [IsScalarTower k⟮X⟯ K E]
    [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] [Algebra k[X] E] [IsScalarTower k[X] k⟮X⟯ E]
    [_root_.FunctionField k E] [Algebra.IsSeparable k⟮X⟯ E]

local instance balancedIntrinsicDecidableEq : DecidableEq k⟮X⟯ := Classical.decEq _

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the intrinsic upper function field the old DVR normalizes the
absolute boundary order by exactly the relative field degree. Hence
the sharp bound is attained in the absolute norm size. -/
theorem SharpCurveAt.least_poleSize (P : OnePole.RationalInfinity k K)
    (Q : OnePole.RationalInfinity k E) {p L H : ℕ} {f : A}
    (h : SharpCurveAt (K := K) P.point f p L H)
    (φ : let n := BalancedCover.smallExponent p L
      FactorCover.Ring f (p*L-n) n →ₐ[A] E) :
    IsLeast (OnePole.poleSize k E '' (Set.range φ \ Set.range (algebraMap A E)))
      (((BalancedCover.smallExponent p L : ℚ)*H/(p*L))/Module.finrank k⟮X⟯ K) := by
  let : Algebra k K := ((algebraMap k[X] K).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := k[X]) (A := K) fun _ => rfl
  let : Algebra k E := ((algebraMap k[X] E).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := k[X]) (A := E) fun _ => rfl
  let I := inftyValuationSubring k
  let V := infiniteIntegers k K
  let W := infiniteIntegers k E
  let : Algebra V E := InfinityTower.relativeAlgebra k K E
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := K) (A := E) fun _ => rfl
  let j : V →+* W := (algebraMap V E).codRestrict W.toSubring fun x =>
    (InfinityTower.mem_relativeClosure_iff k K E _).mp ((integralClosure V E).algebraMap_mem x)
  let : Algebra V W := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := W) (A := E) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := I) (S := V) (A := W) fun c => Subtype.ext
    (IsScalarTower.algebraMap_apply k⟮X⟯ K E (c : k⟮X⟯))
  have : Module.Finite V W := Module.Finite.of_restrictScalars_finite I V W
  have hinj : Function.Injective (algebraMap V W) := fun _ _ eq =>
    ((algebraMap K E).injective.comp (IsFractionRing.injective V K)) (congrArg Subtype.val eq)
  have : Module.IsTorsionFree V W := (Module.isTorsionFree_iff_algebraMap_injective ..).mpr hinj
  let q := Q.point.asIdeal.under V
  let v : HeightOneSpectrum V := ⟨q, Ideal.comap_isPrime _ _, Ideal.IsIntegral.under_ne_bot V Q.point.ne_bot⟩
  have hv : q = P.point.asIdeal := congrArg HeightOneSpectrum.asIdeal (P.unique v)
  have : Q.point.asIdeal.LiesOver P.point.asIdeal := ⟨hv.symm⟩
  have htotal := Ideal.ramificationIdx_tower (R := I) (S := V) (T := W) P.point.asIdeal Q.point.asIdeal
  have hP := OnePole.ramificationIdx_eq_finrank k K P
  have hQ := OnePole.ramificationIdx_eq_finrank k E Q
  change P.point.asIdeal.ramificationIdx I = _ at hP
  change Q.point.asIdeal.ramificationIdx I = _ at hQ
  rw [hP, hQ] at htotal
  have hden : 0 < Q.point.asIdeal.ramificationIdx V := Ideal.ramificationIdx_pos Q.point.asIdeal V
  let d := Module.finrank k⟮X⟯ K
  have hd : (0:ℚ) < d := by exact_mod_cast Module.finrank_pos
  have hnorm (x : E) (hx : x ≠ 0) :
      FactorCover.normalizedBranchOrder V E Q.point x = ↑(-OnePole.poleSize k E x * d) := by
    rw [FactorCover.normalizedBranchOrder_apply Q.point hx]
    have he := OnePole.log_valuation_infty_eq_normDegree k E Q (Units.mk0 x hx)
    change (Q.point.valuation E x).log = (Algebra.norm k⟮X⟯ x).intDegree at he
    rw [he, OnePole.poleSize, htotal, Nat.cast_mul]
    congr 1
    change _ = -(_/((d:ℚ)*_))*d
    field_simp [hd.ne', show (Q.point.asIdeal.ramificationIdx V : ℚ) ≠ 0 by exact_mod_cast hden.ne']
  have hs := FactorChartSize.isLeast_poleSize_of_isGreatest_order
    (s := Set.range φ \ Set.range (algebraMap A E))
    (FactorCover.normalizedBranchOrder V E Q.point) (OnePole.poleSize k E) hd
    (fun x hx hz => hx.2 ⟨0,(map_zero _).trans hz.symm⟩) hnorm (h Q.point φ)
  simpa only [neg_neg] using hs

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
