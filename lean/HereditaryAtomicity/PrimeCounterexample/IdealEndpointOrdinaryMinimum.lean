import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointValuation

/-! # The least pole of the new ideal in the ordinary extension

In the actual globally glued ordinary algebra the numerator of a member of
the divided ideal has an additional old ideal factor in each signed slot.
A primitive residue class for the pole of the ratio separates the slots.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open IdealEndpointGluing Polynomial
open scoped Polynomial WithZero

variable {A E : Type*} [CommRing A] [IsDomain A] [Field E] [Algebra A E]

/-- Every nonzero member of the new ideal retains at least the fraction
`1−θ` of the old minimum. Here sizes are the scaled discrete pole orders,
and all numerator coefficients come from the global ideal-power basis. -/
theorem ordinary_next_ideal_floor (J : Ideal A) {y : E} {H W : A} {Q : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ) (hmeq : m = ℓ*q) (hQ : Q.natDegree < n)
    (hy : y ≠ 0) (hH : H ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (v : Valuation E ℤᵐ⁰) (hinj : Function.Injective (algebraMap A E))
    (hold : ∀ a : A, a ≠ 0 → (((v (algebraMap A E a)).log : ℤ) : ZMod (m+n)) = 0)
    (hprim : IsUnit (((v y).log : ℤ) : ZMod (m+n)))
    (L : NonnegativeAdditiveLength A) (scale θ μ : ℝ) (hscale : 0 ≤ scale)
    (hL : ∀ a : A, a ≠ 0 → L.degree a = scale * (v (algebraMap A E a)).log)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ : ∀ a ∈ J, a ≠ 0 → μ ≤ L.degree a)
    (hratio : scale * (v y).log = θ*(L.degree H/(ℓ : ℝ)))
    (z : extension J y) (hz : z ∈ nextIdeal J y) (hz0 : z ≠ 0) :
    (1-θ)*μ ≤ scale * (v (z : E)).log := by
  classical
  let e := coefficientEquiv J hm hmeq hQ hy hp hgen hli
  let c := e.symm (ratio J y * z)
  have hnum : expansion J y m n c = y * (z : E) := by
    have he := congrArg (fun x : extension J y => (x : E)) (e.apply_symm_apply (ratio J y * z))
    exact he
  have hdiv : expansion J y m n c / y = (z : E) := by
    rw [hnum, mul_div_cancel_left₀ _ hy]
  have hsome : ∃ i : Fin (m+n), (c i : A) ≠ 0 := by
    by_contra! hnone
    have hc : c = 0 := funext fun i => Subtype.ext (hnone i)
    rw [hc, map_zero] at hnum
    exact hz0 (Subtype.ext ((mul_eq_zero.mp hnum.symm).resolve_left hy))
  obtain ⟨i,hi⟩ := hsome
  let vᵢ : extension J y →ₗ[A] A := (J^(m-1-i.val)).subtype.comp <|
    (LinearMap.proj i).comp e.symm.toLinearMap
  have hci : (c i : A) ∈ J ^ (m-1-i.val+1) :=
    numerator_coefficient_mem J hy (m-1-i.val) vᵢ (fun b => (e.symm b i).property) hz
  have hfloor := next_slot_floor L J hℓ hH hp hci hi μ θ hμ0 hμ hθ hθ'
  have hpole := expansion_term_pole_le J v hinj hy hold hprim c 1 i hi
  rw [pow_one, hdiv, show m-1+1=m by omega] at hpole
  have hcast : ((v (algebraMap A E (c i : A))).log : ℝ) +
      (i.val : ℝ)*(v y).log - (m : ℝ)*(v y).log ≤ (v (z : E)).log := by
    exact_mod_cast hpole
  rw [← hratio, hL _ hi] at hfloor
  linarith only [hfloor, mul_le_mul_of_nonneg_left hcast hscale]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
