import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryBoundary
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySuccessor

/-! # Rational infinity on the fraction field of the realized stage -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation Polynomial CharTwoCounterexample
open scoped Polynomial RatFunc WithZero

variable {k K L : Type*} [Field k] [Field K] [Field L]
variable [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L] [IsScalarTower k⟮X⟯ K L]
variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
variable [Algebra.IsSeparable k⟮X⟯ K] [Algebra k K] [IsScalarTower k k[X] K]
variable [Algebra k[X] L] [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L]
variable [Algebra.IsSeparable k⟮X⟯ L] [Algebra k L] [IsScalarTower k k[X] L]
variable {p : ℕ} [Fact p.Prime]

/-- Transporting the signed basis to the realized stage computes the degree
in its own field. The selected coordinates there determine the unique
rational infinity and both integer pole orders. -/
theorem CurveEquation.boundary_of_model {A C ι : Type*} [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [Algebra A C] [FaithfulSMul A C]
    [Algebra A K] [IsFractionRing A K] [Algebra C L] [IsFractionRing C L]
    [Algebra A L] [IsScalarTower A C L] [IsScalarTower A K L] [Fintype ι]
    (P : OnePole.RationalInfinity k K) {e : A} {I : ι ↪ Ideal A} {r : ℕ}
    {U : Finset (AlgebraicClosure (ZMod p))ˣ}
    (Q : CurveEquation p e (P.point.valuation K) I U r)
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log) (f : Q.affine ≃ₐ[A] C) :
    ∃ upper : OnePole.RationalInfinity k L,
      (upper.point.valuation L (algebraMap C L (f (endpoint e 0 Q.lower Q.m Q.n)))).log =
        Q.n * (P.point.valuation K (algebraMap A K e)).log ∧
      (upper.point.valuation L (algebraMap C L (f (ratio e 0 Q.lower Q.m Q.n)))).log =
        Q.m * (P.point.valuation K (algebraMap A K e)).log := by
  have he : e ≠ 0 := fun h => by simp [h] at hP
  let b := (signedBasis e 0 Q.lower he Q.m_pos Q.degree_lt).map f.toLinearEquiv
  have hf := Module.Finite.of_basis b
  have hd : Module.finrank K L = Q.m+Q.n := by
    rw [IsFractionRing.finrank_eq A K C L, Module.finrank_eq_card_basis b]
    simp
    have := Q.m_pos
    omega
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hd ▸ Q.prime.pos)
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable k⟮X⟯ K L
  let g : Q.affine →ₐ[A] L := ((Algebra.ofId C L).restrictScalars A).comp f.toAlgHom
  let x := endpoint e 0 Q.lower Q.m Q.n
  let y := ratio e 0 Q.lower Q.m Q.n
  have hxy : g x * g y = algebraMap K L (algebraMap A K e) := by
    rw [← map_mul, show x*y = algebraMap A Q.affine e from mul_coordinates .., g.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hrel : (g x)^Q.m + (g y)^Q.n + (Q.lower.map (algebraMap A K)).aeval (g y) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, ← map_pow, ← map_pow, ← map_add, ← map_add]
    exact (congrArg g (coordinate_equation e 0 Q.lower Q.m Q.n)).trans (by simp)
  have hdeg := natDegree_map_le (f := algebraMap A K) (p := Q.lower) |>.trans_lt Q.degree_lt
  obtain ⟨upper⟩ := rationalInfinity_of_ordinary_coordinates P Q.m_pos hdeg hP Q.prime
    Q.newtonDegree Q.side hxy hrel hd
  exact ⟨upper, coordinate_poles_at_rationalInfinity P upper Q.m_pos hdeg hP Q.prime
    Q.newtonDegree Q.side hxy hrel hd⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
