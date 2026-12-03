import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryImage
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorStep

/-! # Lift registered signed divisors to the small-block predicate on the affine images -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

variable {k A R Ω : Type*} [CommRing k] [CommRing A] [CommRing R] [Field Ω]
    [Algebra k Ω] [Algebra k A] [Algebra A Ω] [Algebra A R]
    {P O : Subalgebra k Ω} (inc : P≤O) (eq : A ≃ₐ[k] P)
    (compat : ∀ a : A, (eq a:Ω)=algebraMap A Ω a)
    (φ : R →ₐ[A] Ω) (inj : Function.Injective φ) (image : ∀ x : Ω, x∈O ↔ x∈φ.range)
    (size : Ω → ℝ) (y : R) (u : O) (ratio : φ y=(u:Ω))

include compat inj image ratio in
/-- Lift both the input and the cofactor through the actual image of the
presentation, then send the descending old divisor into its own affine image. -/
theorem rawOrdinaryScalar_of_signed (f : A)
    (descent : ∀ h : R, h ∣ algebraMap A R f → size (φ h)<1 →
      ∃ (d : A) (a : ℕ), d ∣ f ∧ h=algebraMap A R d * y^a) :
    RawOrdinaryScalar inc size (eq f) u := by
  intro g dg small
  obtain ⟨d,a,hd,val⟩ := ordinary_descent_on_embedded_order φ inj O.toSubring image f y size descent
    g (Subalgebra.inclusion inc (eq f)) (compat f) dg small
  exact ⟨eq d,a,map_dvd eq hd,by rw [compat,←ratio]; exact val⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
