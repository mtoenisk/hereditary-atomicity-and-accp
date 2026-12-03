import HereditaryAtomicity.PrimeCounterexample.InterleavedMovingRoot

/-! # The literal rational seed of the moving separating charts -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample
open scoped Polynomial RatFunc WithZero

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
private local instance : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Starting with the rational field embedded in the common closure
gives the literal seed as separating coordinate and its actual infinite valuation. -/
theorem MovingPoleChart.of_rational_seed (e : k⟮X⟯ ≃ₐ[k] K) (v : Valuation K ℤᵐ⁰)
    (value : ∀ a : k⟮X⟯, v (e a)=RatFunc.inftyValuation k a) :
    ∃ C : MovingPoleChart (k := k) K, C.coordinate=e RatFunc.X ∧ C.valuation=v := by
  let z := e RatFunc.X
  have hz : Transcendental k z := fun h =>
    RatFunc.transcendental_X (e.symm_apply_apply RatFunc.X ▸ h.algHom e.symm.toAlgHom)
  have map : (rationalParameter z hz).toRingHom=e.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := k[X])
    intro f
    change rationalParameter z hz (algebraMap k[X] k⟮X⟯ f)=e (algebraMap k[X] k⟮X⟯ f)
    rw [rationalParameter_polynomial]
    change aeval (e RatFunc.X) f = _
    rw [aeval_algHom_apply,RatFunc.aeval_X_left_eq_algebraMap]
  let := (rationalParameter z hz).toRingHom.toAlgebra
  let := (aeval z : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let : IsScalarTower k[X] k⟮X⟯ K := IsScalarTower.of_algebraMap_eq
    (fun f => (rationalParameter_polynomial z hz f).symm)
  let u : k⟮X⟯ ≃ₐ[k⟮X⟯] K := { e.toRingEquiv with commutes' := fun c => DFunLike.congr_fun map.symm c }
  let : _root_.FunctionField k K := Module.finite_of_finrank_pos (by
    rw [← u.toLinearEquiv.finrank_eq,Module.finrank_self]; decide)
  let : Algebra.IsSeparable k⟮X⟯ K :=
    (Algebra.IsSeparable.iff_of_equiv_equiv (RingEquiv.refl k⟮X⟯) u.toRingEquiv
      (RingHom.ext fun a => (u.commutes a).symm)).mp inferInstance
  let P := rationalInfinityEquiv u (InfinityTower.seedInfinity k)
  let C : MovingPoleChart (k := k) K := ⟨z,hz,inferInstance,inferInstance,P⟩
  refine ⟨C,rfl,?_⟩
  ext x
  obtain ⟨a,rfl⟩ := e.surjective x
  change P.point.valuation K (u a)=v (e a)
  rw [rationalInfinityEquiv_value,value]
  by_cases ha : a=0
  · simp [ha]
  have h := OnePole.log_valuation_infty_eq_normDegree k k⟮X⟯ (InfinityTower.seedInfinity k) (Units.mk0 a ha)
  change ((InfinityTower.seedInfinity k).point.valuation k⟮X⟯ a).log = (Algebra.norm k⟮X⟯ a).intDegree at h
  simp only [Algebra.norm_self,MonoidHom.id_apply] at h
  rw [show RatFunc.inftyValuation k a = WithZero.exp a.intDegree from RatFunc.inftyValuation_of_nonzero k ha,←h]
  exact (WithZero.exp_log (((InfinityTower.seedInfinity k).point.valuation k⟮X⟯).ne_zero_iff.mpr ha)).symm

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
