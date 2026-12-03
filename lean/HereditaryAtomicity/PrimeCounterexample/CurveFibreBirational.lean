import HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring

/-! # The common fraction field of the constant-on-fibre subring -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring

/-- Multiplication by the nonzero endpoint clears both the numerator and the
denominator of any fraction into the constant-on-fibre subring. -/
theorem constantOnFibre_isFractionRing {D : Type*} [CommRing D] [IsDomain D]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) D] {e : D} (he : e ≠ 0) :
    IsFractionRing (constantOnFibre p e) (FractionRing D) := by
  have hem (a : D) : e * a ∈ constantOnFibre p e :=
    ideal_subset_subringPlusIdeal _ _ (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D x
  refine ⟨⟨e*a, hem a⟩, ⟨e*b, hem b⟩, ?_⟩
  change algebraMap D (FractionRing D) a / algebraMap D _ b =
    algebraMap D _ (e*a) / algebraMap D _ (e*b)
  rw [map_mul, map_mul]
  exact (mul_div_mul_left _ _ ((map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr he)).symm

end HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring
