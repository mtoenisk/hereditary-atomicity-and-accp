import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

/-! # Size estimates for the signed slots of an invertible-ideal endpoint

If `J^ℓ = (H)`, every nonzero coefficient in `J^j` has size at least
`j * λ(H)/ℓ`. Dividing by the jth power of the new ratio retains at least
the fraction `1−θ` of the old ideal minimum, for `θ=m/(m+n)`.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]

/-- The pole of the generator of the principal power bounds every ideal
power, without requiring the ideal itself to be principal. -/
theorem power_coefficient_degree (L : NonnegativeAdditiveLength A) (J : Ideal A)
    {ℓ j : ℕ} (hℓ : 0 < ℓ) {H c : A} (hH : H ≠ 0)
    (hpow : J^ℓ = Ideal.span {H}) (hc : c ∈ J^j) (hc0 : c ≠ 0) :
    j * (L.degree H / (ℓ : ℝ)) ≤ L.degree c := by
  have hp := Ideal.pow_mem_pow hc ℓ
  rw [← pow_mul, Nat.mul_comm j ℓ, pow_mul, hpow, Ideal.span_singleton_pow] at hp
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hp
  have hb0 := right_ne_zero_of_mul (hb ▸ pow_ne_zero ℓ hc0)
  have hdeg := congrArg L.degree hb
  rw [L.map_pow _ hc0, L.map_mul _ _ (pow_ne_zero j hH) hb0, L.map_pow _ hH] at hdeg
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ)).mpr
  linarith [L.nonneg b hb0]

/-- Negative slots are bounded below even after division by a high power of
the ordinary ratio. The two simultaneous lower bounds use membership in J
and the principal-power relation. -/
theorem negative_slot_floor (L : NonnegativeAdditiveLength A) (J : Ideal A)
    {ℓ j : ℕ} (hℓ : 0 < ℓ) (hj : 0 < j) {H c : A} (hH : H ≠ 0)
    (hpow : J^ℓ = Ideal.span {H}) (hc : c ∈ J^j) (hc0 : c ≠ 0)
    (μ θ : ℝ) (hμ : ∀ a ∈ J, a ≠ 0 → μ ≤ L.degree a) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (1-θ)*μ ≤ L.degree c - j*(θ*(L.degree H / (ℓ : ℝ))) := by
  have h1 : c ∈ J := by
    have h := (Ideal.pow_le_pow_right (I := J) (show 1 ≤ j from hj)) hc
    simpa using h
  have hweight := power_coefficient_degree L J hℓ hH hpow hc hc0
  have hle := mul_le_mul_of_nonneg_left hweight hθ
  have hscale := mul_le_mul_of_nonneg_left (hμ c h1 hc0) (sub_nonneg.mpr hθ')
  linarith only [hscale, hle]

omit [IsDomain A] in
/-- Linear coordinate projections with image in an ideal `C` carry the
extended ideal `J B` into `J*C`. -/
theorem coefficient_mem_of_mem_extended (J C : Ideal A) (v : B →ₗ[A] A)
    (hv : ∀ b, v b ∈ C) {z : B} (hz : z ∈ J.map (algebraMap A B)) : v z ∈ J*C := by
  have hle : J • (⊤ : Submodule A B) ≤ Submodule.comap v (J*C : Ideal A) := by
    refine Submodule.smul_le.mpr ?_
    intro a ha b _
    change v (a • b) ∈ J*C
    rw [map_smul]
    exact Ideal.mul_mem_mul ha (hv b)
  apply hle
  rwa [Ideal.smul_top_eq_map]

omit [IsDomain A] in
/-- In the shifted expansion of a member of `J'=JB/y`, the numerator
`yz` has one additional power of J in every coefficient. -/
theorem numerator_coefficient_mem {E : Type*} [Field E] [Algebra A E]
    (J : Ideal A) {y : E} (hy : y ≠ 0) (d : ℕ)
    (v : IdealEndpointGluing.extension J y →ₗ[A] A) (hv : ∀ b, v b ∈ J ^ d)
    {z : IdealEndpointGluing.extension J y} (hz : z ∈ IdealEndpointGluing.nextIdeal J y) :
    v (IdealEndpointGluing.ratio J y * z) ∈ J ^ (d+1) := by
  have hry := Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (IdealEndpointGluing.ratio J y))) hz
  rw [IdealEndpointGluing.ratio_mul_nextIdeal J y hy] at hry
  rw [pow_succ']
  exact coefficient_mem_of_mem_extended J (J^d) v hv hry

/-- The coefficient of signed exponent `i−m` in a nonzero term of the
next ideal has at least the desired size; the sign change includes i=m. -/
theorem next_slot_floor (L : NonnegativeAdditiveLength A) (J : Ideal A)
    {ℓ m i : ℕ} (hℓ : 0 < ℓ) {H c : A} (hH : H ≠ 0)
    (hpow : J^ℓ = Ideal.span {H}) (hc : c ∈ J^(m-1-i+1)) (hc0 : c ≠ 0)
    (μ θ : ℝ) (hμ0 : 0 ≤ μ) (hμ : ∀ a ∈ J, a ≠ 0 → μ ≤ L.degree a)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (1-θ)*μ ≤ L.degree c + ((i : ℝ)-m)*(θ*(L.degree H/(ℓ : ℝ))) := by
  by_cases hi : i < m
  · have hd : m-1-i+1 = m-i := by omega
    rw [hd] at hc
    have h := negative_slot_floor L J hℓ (Nat.sub_pos_of_lt hi) hH hpow hc hc0 μ θ hμ hθ hθ'
    rw [Nat.cast_sub hi.le] at h
    linarith
  · have hmem : c ∈ J := by simpa [show m-1-i=0 by omega] using hc
    have hnonneg : 0 ≤ θ*(L.degree H/(ℓ : ℝ)) :=
      mul_nonneg hθ (div_nonneg (L.nonneg H hH) (Nat.cast_nonneg _))
    have hprod := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_not_gt hi))) hnonneg
    linarith [hμ c hmem hc0, mul_nonneg hθ hμ0]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap
