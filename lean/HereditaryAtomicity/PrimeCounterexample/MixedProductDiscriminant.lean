import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootEtale
import Mathlib.RingTheory.Localization.AsSubring

/-! # A principal open for a family of monic polynomials -/

noncomputable section

set_option maxHeartbeats 40000

namespace HereditaryAtomicity.PrimeCounterexample.MixedProductDiscriminant

open Polynomial
open scoped Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The principal open removes the zero set of the chosen coefficient and
the derivative resultant of the product, including all pairwise collisions. -/
def parameter (b : R) (P : ι → R[X]) : R :=
  b * (∏ i, P i).resultant (∏ i, P i).derivative

/-- The discriminant open is nonempty when the joint polynomial is generically separable. -/
theorem parameter_ne_zero [IsDomain R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) {b : R} (hb : b ≠ 0) (P : ι → R[X])
    (hmon : ∀ i, (P i).Monic) (hs : (∏ i, (P i).map φ).Separable) :
    parameter b P ≠ 0 := by
  let Q := ∏ i, P i
  change b * Q.resultant Q.derivative ≠ 0
  have hm : Q.Monic := monic_prod_of_monic _ _ fun i _ => hmon i
  have hsep : (Q.map φ).Separable := by simpa only [Q, Polynomial.map_prod] using hs
  have hres : IsUnit (φ (Q.resultant Q.derivative)) := by
    rw [separable_def, derivative_map, ← isUnit_resultant_iff_isCoprime (hm.map φ)] at hsep
    simpa only [natDegree_map_eq_of_injective hφ, resultant_map_map] using hsep
  exact mul_ne_zero hb (fun he => hres.ne_zero (by rw [he, map_zero]))

/-- All the localized factors are separable over the principal open as rings. -/
theorem separable_localized (b : R) (P : ι → R[X]) (hmon : ∀ i, (P i).Monic) (i : ι) :
    ((P i).map (algebraMap R (Localization.Away (parameter b P)))).Separable := by
  let S := Localization.Away (parameter b P)
  let φ := algebraMap R S
  let Q := ∏ j, P j
  have hm : Q.Monic := monic_prod_of_monic _ _ fun j _ => hmon j
  have hu : IsUnit (φ b * φ (Q.resultant Q.derivative)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := S) (parameter b P)
  have hsep : (Q.map φ).Separable := MixedOrderedRootAlgebra.separable_map_of_resultant_unit hm φ
    (isUnit_of_mul_isUnit_right hu)
  rw [show Q.map φ = ∏ j, (P j).map φ from Polynomial.map_prod _ _ _] at hsep
  exact hsep.of_dvd (Finset.dvd_prod_of_mem (fun j => (P j).map φ) (Finset.mem_univ i))

end HereditaryAtomicity.PrimeCounterexample.MixedProductDiscriminant
