import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPrime
import HereditaryAtomicity.PrimeCounterexample.InterleavedBoundaryNorm
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryBoundary

/-! # The actual normalized boundary after an ordinary or common-divisor cover -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsDedekindDomain CharTwoCounterexample FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L] [IsScalarTower k⟮X⟯ K L]
    [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] [Algebra k K] [IsScalarTower k k[X] K]
    [Algebra k[X] L] [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L]
    [Algebra.IsSeparable k⟮X⟯ L] [Algebra k L] [IsScalarTower k k[X] L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

private local instance : DecidableEq k⟮X⟯ := Classical.decEq _

omit [Algebra k K] [IsScalarTower k k[X] K] in
set_option backward.isDefEq.respectTransparency false in
/-- Full ramification identifies the prescribed physical boundary with
the normalized place on the moving rational-function chart. The proof also
applies to an inserted separable cover between two ordinary stages. -/
theorem rationalInfinity_of_scaled_boundary
    (P : OnePole.RationalInfinity k K) (w : Valuation L ℤᵐ⁰) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(P.point.valuation K a)^Module.finrank K L) :
    ∃ T : OnePole.RationalInfinity k L, T.point.valuation L = w := by
  let v := RatFunc.inftyValuation k
  have hv : Function.Surjective v := by
    intro a
    by_cases hz : a=0
    · exact ⟨0,v.map_zero.trans hz.symm⟩
    exact ⟨RatFunc.X^a.log,(RatFunc.inftyValuation.X_zpow k _).trans (WithZero.exp_log hz)⟩
  have hseed (a : k⟮X⟯) : (InfinityTower.seedInfinity k).point.valuation k⟮X⟯ a = v a := by
    by_cases ha : a=0
    · simp [ha]
    have h := OnePole.log_valuation_infty_eq_normDegree k k⟮X⟯ (InfinityTower.seedInfinity k) (Units.mk0 a ha)
    change ((InfinityTower.seedInfinity k).point.valuation k⟮X⟯ a).log = (Algebra.norm k⟮X⟯ a).intDegree at h
    simp only [Algebra.norm_self,MonoidHom.id_apply] at h
    rw [show v a = WithZero.exp a.intDegree from RatFunc.inftyValuation_of_nonzero k ha,←h]
    exact (WithZero.exp_log (((InfinityTower.seedInfinity k).point.valuation k⟮X⟯).ne_zero_iff.mpr ha)).symm
  have total (a : k⟮X⟯) : w (algebraMap k⟮X⟯ L a)=(v a)^Module.finrank k⟮X⟯ L := by
    rw [IsScalarTower.algebraMap_apply k⟮X⟯ K L,scale,
      CurveSchedule.valuation_of_rationalInfinity_algebraMap (InfinityTower.seedInfinity k) P,hseed,←pow_mul,
      Module.finrank_mul_finrank]
  obtain ⟨d,P₀,_,q,hq,he,_,_⟩ := arithmetic_boundary_of_scaled_separable v w hv hw total
  let Q := CharTwoCounterexample.SmallDivisorDescent.above P₀ q
  let T := OnePole.rationalInfinityOfFullIndex k L Q he
  exact ⟨T,hq⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
