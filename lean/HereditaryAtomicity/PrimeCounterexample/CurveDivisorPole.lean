import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryStageBoundary
import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

/-! # The divisor-descent valuation of an ordinary curve presentation

The signed basis is evaluated at the rational infinity of the realized
upper curve. Its old coefficients, endpoint, and ratio are measured by
this same valuation on the affine presentation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation OrdinaryBasisSize CharTwoCounterexample
open scoped WithZero Polynomial RatFunc

section Boundary

variable {k A K L ι : Type*} [Field k] [CommRing A] [Field K] [Field L] [Fintype ι]
variable [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L] [IsScalarTower k⟮X⟯ K L]
variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
variable [Algebra.IsSeparable k⟮X⟯ K]
variable [Algebra k[X] L] [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L]
variable [Algebra.IsSeparable k⟮X⟯ L]
variable [Algebra A K] [FaithfulSMul A K] [Algebra A L] [IsScalarTower A K L]
variable {p : ℕ} [Fact p.Prime] {e : A} {I : ι ↪ Ideal A}
variable {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}

/-- In any realization of the ordinary coordinates, the comap of the upper
rational place gives all three boundary tests for ordinary divisor descent.
The additional restriction formula applies to every old coefficient. -/
theorem CurveEquation.divisor_pole_data
    (P : OnePole.RationalInfinity k K) (T : OnePole.RationalInfinity k L)
    (Q : CurveEquation p e (P.point.valuation K) I U r)
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log)
    (φ : Q.affine →ₐ[A] L) (hd : Module.finrank K L = Q.m+Q.n) :
    let v := (T.point.valuation L).comap φ.toRingHom
    let x := endpoint e 0 Q.lower Q.m Q.n
    let y := ratio e 0 Q.lower Q.m Q.n
    PoleClasses (A := A) v x y Q.m Q.n ∧
      (∀ a : A, (v (algebraMap A Q.affine a)).log =
        ((Q.m+Q.n : ℕ) : ℤ) * (P.point.valuation K (algebraMap A K a)).log) ∧
      0 ≤ (v x).log ∧
      ((Q.m+Q.n : ℕ) : ℝ) * (v y).log = (Q.m : ℝ) * (v (algebraMap A Q.affine e)).log := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hd ▸ Q.prime.pos)
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable k⟮X⟯ K L
  let v := P.point.valuation K
  let u := T.point.valuation L
  let x := endpoint e 0 Q.lower Q.m Q.n
  let y := ratio e 0 Q.lower Q.m Q.n
  have hv (a : K) : u (algebraMap K L a) = v a ^ (Q.m+Q.n) := by
    rw [← hd]
    exact valuation_of_rationalInfinity_algebraMap P T a
  have hxy : φ x * φ y = algebraMap K L (algebraMap A K e) := by
    rw [← map_mul, show x*y = algebraMap A Q.affine e from mul_coordinates .., φ.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hrel : (φ x)^Q.m + (φ y)^Q.n + (Q.lower.map (algebraMap A K)).aeval (φ y) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, ← map_pow, ← map_pow, ← map_add, ← map_add]
    exact (congrArg φ (coordinate_equation e 0 Q.lower Q.m Q.n)).trans (by simp)
  have hdeg := natDegree_map_le (f := algebraMap A K) (p := Q.lower) |>.trans_lt Q.degree_lt
  have he : algebraMap A K e ≠ 0 := fun h => by simp [h] at hP
  have hc := OrdinaryInfinity.coprime_constant_pole_of_prime v Q.prime Q.m_pos
    (Int.natAbs_pos.mpr hP.ne') Q.newtonDegree
  have H := poleClasses_of_ramification (A := A) v u Q.prime hv Q.m_pos hdeg he hc Q.side
    hxy (by simpa only [map_zero] using hrel)
  obtain ⟨hx, hy⟩ := coordinate_poles_at_rationalInfinity P T Q.m_pos hdeg hP Q.prime
    Q.newtonDegree Q.side hxy hrel hd
  have hcoeff (a : A) : (u (φ (algebraMap A Q.affine a))).log =
      ((Q.m+Q.n : ℕ) : ℤ) * (v (algebraMap A K a)).log := by
    rw [φ.commutes, IsScalarTower.algebraMap_apply A K L, hv, WithZero.log_pow, Int.nsmul_eq_mul]
  refine ⟨PoleClasses.comap φ u H, hcoeff, ?_, ?_⟩
  · change 0 ≤ (u (φ x)).log
    rw [hx]
    exact mul_nonneg (Nat.cast_nonneg _) hP.le
  · change ((Q.m+Q.n : ℕ) : ℝ) * ((u (φ y)).log : ℝ) =
      (Q.m : ℝ) * ((u (φ (algebraMap A Q.affine e))).log : ℝ)
    rw [hy, hcoeff]
    push_cast
    ring

end Boundary

/-- The degree input to `divisor_pole_data` follows from the signed
basis on the ordinary presentation, including after identifying it with
an affine model inside the upper fraction field. -/
theorem CurveEquation.finrank_of_affine_model {A C K L ι : Type*}
    [CommRing A] [IsDomain A] [CommRing C] [IsDomain C] [Algebra A C] [FaithfulSMul A C]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra C L] [IsFractionRing C L]
    [Algebra K L] [Algebra A L] [IsScalarTower A C L] [IsScalarTower A K L] [Fintype ι]
    {v : Valuation K ℤᵐ⁰} {e : A} {p : ℕ} [Fact p.Prime] {I : ι ↪ Ideal A}
    {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ} (Q : CurveEquation p e v I U r)
    (he : e ≠ 0) (f : Q.affine ≃ₐ[A] C) : Module.finrank K L = Q.m + Q.n := by
  let b := (signedBasis e 0 Q.lower he Q.m_pos Q.degree_lt).map f.toLinearEquiv
  let := Module.Finite.of_basis b
  rw [IsFractionRing.finrank_eq A K C L, Module.finrank_eq_card_basis b]
  simp
  have := Q.m_pos
  omega

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
