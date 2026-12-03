import HereditaryAtomicity.PrimeCounterexample.MixedAffineFormula

/-! # Exact multiplicity of a marked divisor at its affine height-one zeros -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection MixedHeightOne MixedAffineFormula CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors

/-- When a radical ideal has principal ℓth power, every height-one zero
of its generator has order precisely ℓ. The bound persists in any affine
stage in which the original ideal remains radical. -/
theorem marked_order_eq {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (I : Ideal A) (hrad : I.IsRadical) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {t : A} (ht : t ≠ 0) (power : I^ℓ = Ideal.span {t})
    (P : HeightOnePoint A) (hP : t ∈ P.val.asIdeal) : affineOrder A P t = ℓ := by
  let f := algebraMap A (Base P)
  have hn : f t ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective (Base P)
    P.val.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ht
  let : P.val.asIdeal.FiniteHeight := ⟨Or.inr (by simp [P.property])⟩
  have hmin : P.val.asIdeal ∈ (Ideal.span {t}).minimalPrimes := by
    apply Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hP))
    rw [P.property]
    exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht)
  have hloc : I.map f = (closedPoint P).asIdeal := by
    change I.map (algebraMap A (Base P)) = IsLocalRing.maximalIdeal (Base P)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.val.asIdeal (Base P),
      ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Base P) P.val.asIdeal _ hmin,
      ← IsLocalization.map_radical P.val.asIdeal.primeCompl, ← power, I.radical_pow hℓ, hrad.radical]
  have hspan : Ideal.span {f t} = (closedPoint P).asIdeal ^ ℓ := by
    rw [← hloc, ← Ideal.map_pow, power, Ideal.map_span, Set.image_singleton]
  unfold affineOrder ord
  rw [(closedPoint P).intValuation_eq_exp_neg_multiplicity hn, WithZero.log_exp, neg_neg,
    hspan, multiplicity_pow_self (closedPoint P).ne_bot (Ideal.isUnit_iff.not.mpr (closedPoint P).isPrime.ne_top)]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
