import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverAssembly

/-! # Choosing one old endpoint prime for the complete-round exponent bound -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain Polynomial
open scoped Polynomial WithZero

/-- A positive boundary pole rules out a unit in any affine order on
which all the functions have nonnegative pole order. -/
theorem not_isUnit_of_endpoint_pole {B E : Type*} [CommRing B] [Field E]
    (j : B →+* E) (v : Valuation E ℤᵐ⁰) (nonneg : ∀ a : B, 0≤(v (j a)).log)
    (z : B) (positive : 0<(v (j z)).log) : ¬IsUnit z := by
  rintro ⟨u,rfl⟩
  have prod : v (j (u:B))*v (j (↑(u⁻¹):B))=1 := by
    rw [← v.map_mul,← j.map_mul]
    simp
  have h := congrArg WithZero.log prod
  rw [WithZero.log_mul (left_ne_zero_of_mul (prod.trans_ne one_ne_zero))
    (right_ne_zero_of_mul (prod.trans_ne one_ne_zero)),WithZero.log_one] at h
  exact (not_lt_of_ge (nonneg (↑(u⁻¹):B))) (by omega)

/-- A nonzero nonunit endpoint has a height-one zero. One such zero
controls every late exponent for a dividend, even if its order there is
zero. This applies to the old-normalization terminal-sheet theorem. -/
theorem eventual_orders_of_endpoint_sheets {k Ω B : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Algebra k[X] Ω] [IsScalarTower k k[X] Ω] [CommRing B] [IsDedekindDomain B] (E : ℕ → IntermediateField k Ω) (y : ℕ → Ω)
    (f : Ω) (z old : B) (nz : z≠0) (nonunit : ¬IsUnit z)
    (sheets : ∀ v ∈ normalizedEndpointZeros z, ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (E j) (y i) f (localMultiplicity v z) (localMultiplicity v old)) :
    ∃ cut seed ord : ℕ, 0<seed ∧ ∀ i ≥ cut, ∃ F : IntermediateField k Ω,
      NormalizedPairOrders F (y i) f seed ord := by
  obtain ⟨M,hM,hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr nonunit)
  let v : HeightOneSpectrum B := ⟨M,hM.isPrime,fun eq => nz (Ideal.mem_bot.mp (eq ▸ hm))⟩
  have hv : v ∈ normalizedEndpointZeros z := hm
  have h := (v.intValuation_lt_one_iff_mem z).mpr hv
  rw [v.intValuation_eq_exp_neg_multiplicity nz,WithZero.exp_lt_one_iff] at h
  have pos : 0<localMultiplicity v z := by exact_mod_cast (neg_lt_zero.mp h)
  obtain ⟨cut,points⟩ := sheets v hv
  refine ⟨cut,localMultiplicity v z,localMultiplicity v old,pos,fun i hi => ?_⟩
  obtain ⟨j,orders⟩ := points i hi
  exact ⟨E j,orders⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
