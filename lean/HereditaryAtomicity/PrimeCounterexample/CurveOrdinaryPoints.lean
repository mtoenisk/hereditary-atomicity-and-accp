import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.CurvePointSeparation

/-! # Separation of geometric lifts to the selected affine ring -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation
open scoped WithZero

variable {p : ℕ} [Fact p.Prime]
variable {A K ι : Type*} [CommRing A] [Field K] [Algebra A K] [Fintype ι]
variable {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
variable {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {round : ℕ}
variable (Q : CurveEquation p e v I twists round)

private theorem CurveEquation.lift_isRoot (β : Q.affine →+* AlgebraicClosure (ZMod p))
    {i : ι} (hβ : RingHom.ker (β.comp (algebraMap A _)) = I i)
    (hy : β (ratio e 0 Q.lower Q.m Q.n) ≠ 0) :
    ((ordinarySpecialization (Ideal.Quotient.mk (I i) e)
        (Q.lower.map (Ideal.Quotient.mk (I i))) Q.m Q.n).map
      (pointResidueHom (β.comp (algebraMap A _)) hβ)).IsRoot (β (ratio e 0 Q.lower Q.m Q.n)) := by
  let x := endpoint e 0 Q.lower Q.m Q.n
  let y := ratio e 0 Q.lower Q.m Q.n
  apply ordinary_nonzero_ratio_isRoot e Q.lower Q.m_pos _ (β x) _ _ _ hy
  · exact (map_mul β x y).symm.trans (congrArg β (mul_coordinates ..))
  · have h := congrArg β (coordinate_equation e 0 Q.lower Q.m Q.n)
    have heval := map_aeval_eq_aeval_map (ψ := β) (φ := β.comp (algebraMap A Q.affine))
      (by ext; simp) Q.lower y
    have hEval : β (Q.lower.aeval y) = (Q.lower.map (β.comp (algebraMap A Q.affine))).eval (β y) := heval
    change β (x ^ Q.m + y ^ Q.n + Q.lower.aeval y) = β (algebraMap A Q.affine 0) at h
    simpa only [map_add, map_pow, hEval, map_zero] using h

/-- If the ratio vanishes at a point of the ordinary cover, the endpoint
does not vanish there, since the constant coefficient is one. -/
theorem CurveEquation.endpoint_ne_zero_at_ratio_zero (β : Q.affine →+* AlgebraicClosure (ZMod p))
    (hy : β (ratio e 0 Q.lower Q.m Q.n) = 0) :
    β (endpoint e 0 Q.lower Q.m Q.n) ≠ 0 := by
  let x := endpoint e 0 Q.lower Q.m Q.n
  let y := ratio e 0 Q.lower Q.m Q.n
  let f := β.comp (algebraMap A Q.affine)
  have heval := map_aeval_eq_aeval_map (ψ := β) (φ := f) (by ext; rfl) Q.lower y
  have hEval : β (Q.lower.aeval y) = (Q.lower.map f).eval (β y) := heval
  have h := congrArg β (coordinate_equation e 0 Q.lower Q.m Q.n)
  change β (x ^ Q.m + y ^ Q.n + Q.lower.aeval y) = β (algebraMap A Q.affine 0) at h
  apply ordinary_endpoint_ne_zero_at_ratio_zero Q.m_pos ((Nat.zero_le _).trans_lt Q.degree_lt)
    (Q.lower.map f) (by rw [coeff_map, Q.constant, map_one]; exact one_ne_zero) _ hy
  simpa only [map_add, map_pow, map_zero, hEval] using h

/-- Nonzero ratios of arbitrary lifts of different protected geometric points
avoid the specified twists, even when the two points have equal closed kernel. -/
theorem CurveEquation.separates_lifts (α β : Q.affine →+* AlgebraicClosure (ZMod p))
    {i j : ι} (hα : RingHom.ker (α.comp (algebraMap A _)) = I i)
    (hβ : RingHom.ker (β.comp (algebraMap A _)) = I j)
    (hne : α.comp (algebraMap A _) ≠ β.comp (algebraMap A _))
    (hx : α (ratio e 0 Q.lower Q.m Q.n) ≠ 0) (hy : β (ratio e 0 Q.lower Q.m Q.n) ≠ 0) :
    β (ratio e 0 Q.lower Q.m Q.n) / α (ratio e 0 Q.lower Q.m Q.n) ∉
      Units.val '' (twists : Set (AlgebraicClosure (ZMod p))ˣ) :=
  Q.separates i j _ _ hα hβ hne _ _ (Q.lift_isRoot α hα hx) (Q.lift_isRoot β hβ hy)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
