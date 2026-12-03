import HereditaryAtomicity.PrimeCounterexample.MixedLinearPencil
import HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

/-!
# Generic cubic sections through one geometric root

After prescribing a root, the cubic constant coefficient is determined by the
linear coefficient. Dividing by the prescribed linear factor leaves a primitive
linear pencil. Its generic irreducibility accounts for transitivity on the other
roots after adjoining the first one.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedAnchoredSection

open Polynomial
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The constant term can be adjusted to make any non-pole a root. -/
def fixedValue (U V : K[X]) (a : K) : K := -U.eval a / V.eval a

def numerator (U V : K[X]) (a : K) := U + C (fixedValue U V a)*V

/-- The pencil's numerator after removing the prescribed root. -/
def dividedDifference (U V : K[X]) (a : K) := numerator U V a /ₘ (X-C a)

theorem remove_root (U V : K[X]) (a : K) (ha : V.eval a ≠ 0) :
    (X-C a)*dividedDifference U V a = numerator U V a := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  simp [IsRoot, numerator, fixedValue, ha]

theorem coprime_dividedDifference (U V : K[X]) (a : K) (ha : V.eval a ≠ 0)
    (hc : IsCoprime U V) : IsCoprime (dividedDifference U V a) V := by
  obtain ⟨s,t,h⟩ := hc
  have hn : IsCoprime (numerator U V a) V := ⟨s,t-s*C (fixedValue U V a),by
    unfold numerator
    linear_combination h⟩
  exact hn.of_isCoprime_of_dvd_left ⟨X-C a, (remove_root U V a ha).symm.trans (mul_comm ..)⟩

theorem natDegree_dividedDifference (U V : K[X]) (a : K) (hd : V.natDegree < U.natDegree) :
    (dividedDifference U V a).natDegree = U.natDegree - 1 := by
  rw [dividedDifference, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C, numerator,
    natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hd)]

/-- The univariate polynomial for a generic section constrained to pass
through the chosen point. The remaining parameter is the coefficient of X. -/
def sectionPolynomial (U V : K[X]) (a : K) : (RatFunc K)[X] :=
  let ι := algebraMap K (RatFunc K)
  U.map ι + V.map ι * (C (ι (fixedValue U V a)) + C RatFunc.X * (X-C (ι a)))

theorem factored_section (U V : K[X]) (a : K) (ha : V.eval a ≠ 0) :
    sectionPolynomial U V a = (X-C (algebraMap K (RatFunc K) a)) *
      ((dividedDifference U V a).map (algebraMap K (RatFunc K)) +
        C RatFunc.X * V.map (algebraMap K (RatFunc K))) := by
  let ι := algebraMap K (RatFunc K)
  have h := congrArg (Polynomial.map ι) (remove_root U V a ha)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, map_C, numerator,
    Polynomial.map_add] at h
  unfold sectionPolynomial
  dsimp only
  linear_combination -h

/-- The other roots form one irreducible factor over the field of the remaining
linear coefficient. The degree is exactly one less than that of U. -/
theorem residual_irreducible (U V : K[X]) (a : K) (ha : V.eval a ≠ 0)
    (hc : IsCoprime U V) (hd : V.natDegree+1 < U.natDegree) :
    let P := sectionPolynomial U V a /ₘ (X-C (algebraMap K (RatFunc K) a))
    Irreducible P ∧ P.natDegree = U.natDegree-1 := by
  rw [factored_section U V a ha, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  let D := dividedDifference U V a
  have hdeg : D.natDegree = U.natDegree-1 := natDegree_dividedDifference U V a (by omega)
  have hV : V ≠ 0 := fun he => ha (by simp [he])
  have hD : V.natDegree < D.natDegree := by omega
  refine ⟨irreducible_linearPencil_ratFunc D V (coprime_dividedDifference U V a ha hc) hV
    (lt_of_lt_of_le (by omega : 0 < D.natDegree) (le_max_left ..)), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_map]
  · exact hdeg
  · simpa only [natDegree_map] using
      (natDegree_C_mul_le (a := (RatFunc.X : RatFunc K)) (f := V.map (algebraMap K (RatFunc K)))).trans_lt
        (by simpa only [natDegree_map] using hD)

end
end HereditaryAtomicity.PrimeCounterexample.MixedAnchoredSection
