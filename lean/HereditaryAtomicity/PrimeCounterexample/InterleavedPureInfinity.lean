import HereditaryAtomicity.PrimeCounterexample.InterleavedRationalParameter
import HereditaryAtomicity.CharTwoCounterexample.OnePole

/-! # A change of separating coordinate preserves the unique rational infinity -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsDedekindDomain FunctionField FunctionField.Chart CharTwoCounterexample
open scoped Polynomial RatFunc

section Parameter
variable {k F G : Type*} [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G]

/-- An equivalence carrying the new coordinate to the old coordinate fixes
the abstract rational function parameter, including rational denominators. -/
def rationalParameterEquiv (e : F ≃ₐ[k] G) (z : F) (w : G) (h : e z = w)
    (hz : Transcendental k z) (hw : Transcendental k w) :
    letI := (rationalParameter z hz).toRingHom.toAlgebra
    letI := (rationalParameter w hw).toRingHom.toAlgebra
    F ≃ₐ[k⟮X⟯] G := by
  have commute : e.toRingHom.comp (rationalParameter z hz).toRingHom =
      (rationalParameter w hw).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := k[X])
    intro q
    change e (rationalParameter z hz (algebraMap k[X] k⟮X⟯ q)) =
      rationalParameter w hw (algebraMap k[X] k⟮X⟯ q)
    rw [rationalParameter_polynomial, rationalParameter_polynomial, ← h]
    exact (aeval_algHom_apply e.toAlgHom z q).symm
  letI := (rationalParameter z hz).toRingHom.toAlgebra
  letI := (rationalParameter w hw).toRingHom.toAlgebra
  exact { e.toRingEquiv with commutes' := DFunLike.congr_fun commute }

end Parameter

section Infinity
variable {k F G : Type*} [Field k] [Field F] [Field G]
    [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k[X] k⟮X⟯ F]
    [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]
    [Algebra k[X] G] [Algebra k⟮X⟯ G] [IsScalarTower k[X] k⟮X⟯ G]
    [_root_.FunctionField k G] [Algebra.IsSeparable k⟮X⟯ G]

private local instance : DecidableEq (RatFunc k) := Classical.decEq _

/-- Transport the unique degree-one place through the equivalence of the
two charts. This applies to Frobenius after the separating coordinate is rooted. -/
def rationalInfinityEquiv (e : F ≃ₐ[k⟮X⟯] G) (P : OnePole.RationalInfinity k F) :
    OnePole.RationalInfinity k G := by
  let u := ((e.restrictScalars (inftyValuationSubring k)).mapIntegralClosure).restrictScalars k
  let t := HeightOneSpectrum.equivOfRingEquiv u.toRingEquiv
  refine ⟨t P.point, fun q => ?_, ?_⟩
  · exact (t.apply_symm_apply q).symm.trans (congrArg t (P.unique (t.symm q)))
  · have degree := (Ideal.quotientEquivAlg P.point.asIdeal (t P.point).asIdeal u
        (Ideal.comap_symm u.toRingEquiv)).toLinearEquiv.finrank_eq
    exact degree.symm.trans P.rational

/-- The normalized valuation in the new chart has exactly the old values
under the equivalence, including at zero. -/
theorem rationalInfinityEquiv_value (e : F ≃ₐ[k⟮X⟯] G) (P : OnePole.RationalInfinity k F) (a : F) :
    (rationalInfinityEquiv e P).point.valuation G (e a) = P.point.valuation F a := by
  by_cases ha : a=0
  · simp [ha]
  let Q := rationalInfinityEquiv e P
  have hb := (map_ne_zero_iff _ e.injective).mpr ha
  have H := OnePole.log_valuation_infty_eq_normDegree k F P (Units.mk0 a ha)
  have J := OnePole.log_valuation_infty_eq_normDegree k G Q (Units.mk0 (e a) hb)
  change (P.point.valuation F a).log = (Algebra.norm k⟮X⟯ a).intDegree at H
  change (Q.point.valuation G (e a)).log = (Algebra.norm k⟮X⟯ (e a)).intDegree at J
  rw [Algebra.norm_eq_of_algEquiv] at J
  simpa [WithZero.exp_log, ha, hb] using congrArg WithZero.exp (J.trans H.symm)

end Infinity
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
