import HereditaryAtomicity.PrimeCounterexample.CurveStageField

/-! # Dedekind stage rings of the fixed prime-field tower -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

variable {p : ℕ} [Fact p.Prime]

/-- Every scheduled affine stage is finite over the polynomial seed and
normal, so its height-one primes support the ordinary divisor calculation. -/
theorem Stage.dedekind (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    IsDedekindDomain S.ring := by
  let := S.finite
  let := S.normal
  have := IsNoetherianRing.of_finite (CurveSeed.Ring p) S.ring
  have := Ring.DimensionLEOne.of_isIntegral (CurveSeed.Ring p) S.ring
  exact (isDedekindDomain_iff S.ring (FractionRing S.ring)).mpr
    ⟨inferInstance, inferInstance, inferInstance, (isIntegrallyClosed_iff _).mp S.normal⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
