import HereditaryAtomicity.PrimeCounterexample.HayesFixedDescent
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Descent of Frobenius-fixed polynomial coefficients -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A polynomial fixed by coefficient Frobenius has coefficients in the rational field. -/
theorem exists_polynomial_over_constants [Fintype K] (g : MvPolynomial ι E)
    (hg : MvPolynomial.map (FiniteField.frobeniusAlgHom K E).toRingHom g = g) :
    ∃ u : MvPolynomial ι K, MvPolynomial.map (algebraMap K E) u = g := by
  classical
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro y hy
  obtain ⟨a, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
  apply (pow_card_eq_self_iff_mem_range K _).mp
  change (FiniteField.frobeniusAlgHom K E).toRingHom (g.coeff a) = g.coeff a
  simpa only [MvPolynomial.coeff_map] using
    congrArg (fun p : MvPolynomial ι E => p.coeff a) hg

end HereditaryAtomicity.PrimeCounterexample.MixedFixedParameterOpen
