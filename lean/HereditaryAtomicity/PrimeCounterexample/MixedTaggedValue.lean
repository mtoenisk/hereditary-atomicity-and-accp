import HereditaryAtomicity.PrimeCounterexample.MixedCoefficientBound
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProtected

/-! # Valuative ordinary data from the selected cubic and generator tags -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedProjection

open Polynomial TwoEndpointProjection
open scoped Polynomial

/-- Low slots contain the selected cubic and the two unit markers. -/
private def lowCoeff {k : Type*} [Field k] (c₀ c₁ c₂ c₃ : k) : ℕ → k
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 5 => 1
  | 6 => 1
  | _ => 0

/-- The ordinary valuation estimate uses the old tags' bound immediately,
without any degree bound on the field extension containing the new cubic. -/
def ordinaryValueStep_of_tagged {k K Γ : Type*} [Field k] [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (f : k →+* K)
    (hk : ∀ c, v (f c) ≤ 1) (I : Finset ℕ) (a : ℕ → K) (c₀ c₁ c₂ c₃ : k)
    {d H N m n : ℕ} {e x y form : K} {U : Γ} (hU : 1 ≤ U)
    (hxy : x*y = e)
    (heq : x^m+y^n+(oldTagged I a ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map f)).eval y = form^N)
    (ha : ∀ j ∈ I, v (a j) ≤ max (v e) U ^ d)
    (hI : ∀ j ∈ I, 6 < j ∧ j ≤ H) (hH : 6 ≤ H) (hd : d < N) (hdm : 4*d ≤ m)
    (hHm : 2*H < m) (hNm : N ≤ m) (hmn : m ≤ n) : OrdinaryValueStep v e x y form U N m := by
  classical
  let c := lowCoeff c₀ c₁ c₂ c₃
  let coeff (j : ℕ) := if j ∈ I then a j else f (c j)
  have hdis : Disjoint I (Finset.range 7) := Finset.disjoint_left.mpr (fun {j} hI' hlow =>
    (Nat.not_lt_of_ge ((hI j hI').1)) (Finset.mem_range.mp hlow))
  refine ⟨n,d,H,I ∪ Finset.range 7,coeff,hxy.symm,?_,?_,?_,hd,hdm,hHm,hNm,hmn⟩
  · rw [Finset.sum_union hdis]
    have ht : ∑ j ∈ I, coeff j * y ^ j = ∑ j ∈ I, a j * y ^ j :=
      Finset.sum_congr rfl (fun j hj => by simp [coeff,hj])
    have hl : ∑ j ∈ Finset.range 7, coeff j * y ^ j =
        ∑ j ∈ Finset.range 7, f (c j) * y ^ j :=
      Finset.sum_congr rfl fun j hj => by
        have hnot : j ∉ I := fun h => Finset.disjoint_left.mp hdis h hj
        simp only [coeff, ite_eq_right hnot]
    rw [ht,hl]
    simp [oldTagged, MixedOrdinary.cubic, eval_finsetSum, Finset.sum_range_succ, c, lowCoeff] at heq ⊢
    linear_combination heq
  · intro j _
    by_cases hj : j ∈ I
    · simpa [coeff,hj] using ha j hj
    · simpa [coeff,hj] using (hk (c j)).trans
        (one_le_pow₀ (hU.trans (le_max_right (v e) U)) : 1 ≤ max (v e) U ^ d)
  · intro j hj
    rcases Finset.mem_union.mp hj with hi | hj
    · exact (hI j hi).2
    · exact (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hH

end HereditaryAtomicity.PrimeCounterexample.MixedProjection
