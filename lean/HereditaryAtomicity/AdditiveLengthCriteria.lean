import HereditaryAtomicity.ExactPowerGrowth

/-!
# Scalar additive lengths and positive probability gaps

A certificate is finite-valued, nonnegative and additive on nonzero elements.
Its value at zero is immaterial. Units are proved to have value zero. Existence
of a uniformly positive nonunit floor is equivalent to a positive probability
gap under the conductor hypotheses, without representing every scalar function
by a measure and without atomicity.
-/
noncomputable section
namespace HereditaryAtomicity

/-- A finite real degree nonnegative and additive away from zero. -/
structure NonnegativeAdditiveLength (R : Type*) [CommRing R] [IsDomain R] where
  degree : R → ℝ
  nonneg : ∀ a, a ≠ 0 → 0 ≤ degree a
  map_mul : ∀ a b, a ≠ 0 → b ≠ 0 → degree (a * b) = degree a + degree b

section Generic
variable {R : Type*} [CommRing R] [IsDomain R]

/-- A positive floor concerns every nonzero intrinsic nonunit. -/
def HasPositiveAdditiveLength (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  ∃ L : NonnegativeAdditiveLength R, ∃ δ : ℝ, 0 < δ ∧
    ∀ a : R, a ≠ 0 → ¬ IsUnit a → δ ≤ L.degree a

@[simp] theorem NonnegativeAdditiveLength.map_one (L : NonnegativeAdditiveLength R) :
    L.degree 1 = 0 := by
  have h := L.map_mul 1 1 one_ne_zero one_ne_zero
  simp only [one_mul] at h
  linarith

/-- Unit-zero is a consequence, rather than an extra certificate assumption. -/
theorem NonnegativeAdditiveLength.map_unit (L : NonnegativeAdditiveLength R)
    (a : R) (ha : IsUnit a) : L.degree a = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have h := L.map_mul (u : R) (↑(u⁻¹) : R) u.ne_zero (u⁻¹).ne_zero
  simp only [Units.mul_inv, L.map_one] at h
  have hpos := L.nonneg (u : R) u.ne_zero
  have hinv := L.nonneg (↑(u⁻¹) : R) (u⁻¹).ne_zero
  linarith

/-- Additivity computes every nonzero-element power exactly. -/
theorem NonnegativeAdditiveLength.map_pow (L : NonnegativeAdditiveLength R)
    (a : R) (ha : a ≠ 0) (n : ℕ) : L.degree (a ^ n) = (n : ℝ) * L.degree a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, L.map_mul _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

/-- Every actual nonunit factorization obeys the scalar gap inequality. -/
theorem NonnegativeAdditiveLength.card_mul_le (L : NonnegativeAdditiveLength R)
    (δ : ℝ) (hgap : ∀ a : R, a ≠ 0 → ¬ IsUnit a → δ ≤ L.degree a)
    {x : R} (hx : x ≠ 0) (s : Multiset R)
    (hnu : ∀ a ∈ s, ¬ IsUnit a) (hfac : Associated s.prod x) :
    (s.card : ℝ) * δ ≤ L.degree x :=
  Factorization.factorization_card_mul_le_realDegree L.degree L.map_unit L.map_mul hx δ
    (fun a ha _ => L.nonneg a ha) (fun a ha _ hanu => hgap a ha hanu) s hnu hfac

/-- A positive gap yields the precise constant L(pi)/delta at every power. -/
theorem NonnegativeAdditiveLength.power_card_le (L : NonnegativeAdditiveLength R)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ a : R, a ≠ 0 → ¬ IsUnit a → δ ≤ L.degree a)
    (π : R) (hπ0 : π ≠ 0) (n : ℕ) (s : Multiset R)
    (hnu : ∀ a ∈ s, ¬ IsUnit a) (hfac : Associated s.prod (π ^ n)) :
    (s.card : ℝ) ≤ (n : ℝ) * (L.degree π / δ) := by
  have h := L.card_mul_le δ hgap (pow_ne_zero n hπ0) s hnu hfac
  rw [L.map_pow π hπ0 n] at h
  simpa only [mul_div_assoc] using (le_div_iff₀ hδ).mpr h

/-- Scalar positive-gap data supplies one uniform linear power bound. -/
theorem NonnegativeAdditiveLength.hasLinearPowerFactorBound
    (L : NonnegativeAdditiveLength R) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ a : R, a ≠ 0 → ¬ IsUnit a → δ ≤ L.degree a)
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π) :
    HasLinearPowerFactorBound π :=
  ⟨L.degree π / δ, div_pos (hδ.trans_le (hgap π hπ0 hπnu)) hδ,
    fun n _ s hnu hfac => L.power_card_le hδ hgap π hπ0 n s hnu hfac⟩

/-- Scalar positive-gap data gives ordinary BF directly, without conductor. -/
theorem isBFDomain_of_positiveAdditiveLength (h : HasPositiveAdditiveLength R) :
    Factorization.IsBFDomain R := by
  obtain ⟨L, δ, hδ, hgap⟩ := h
  intro x hx
  exact Factorization.hasBoundedFactorizations_of_realDegree L.degree L.map_unit L.map_mul
    hx δ hδ (fun a ha _ => L.nonneg a ha) (fun a ha _ hanu => hgap a ha hanu)

end Generic

section Local
variable {K : Type*} [Field K] (R : Subring K)
    [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

local instance : MeasurableSpace (MaximalSpectrum (integralClosure R K)) := borel _
local instance : BorelSpace (MaximalSpectrum (integralClosure R K)) := ⟨rfl⟩

/-- Every actual regular probability supplies one scalar additive degree. -/
def localNormalizationProbabilityLength (μ : LocalNormalizationProbabilityMeasure R K) :
    NonnegativeAdditiveLength R where
  degree := localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ
  nonneg := localNormalizationMeasureDegree_nonneg R hfield hB π hπ0 hπnu μ
  map_mul := localNormalizationMeasureDegree_mul R hfield hB π hπ0 hπnu μ

/-- The maximizing measure supplies a positive scalar length whenever beta>0.
This direction needs no conductor. -/
theorem positiveAdditiveLength_of_measureBeta_pos
    (hβ : 0 < localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu) :
    HasPositiveAdditiveLength R := by
  obtain ⟨μ, hμ⟩ := localNormalizationMeasureBeta_regular_optimizer R hfield hB π hπ0 hπnu
  refine ⟨localNormalizationProbabilityLength R hfield hB π hπ0 hπnu μ,
    localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu, hβ, ?_⟩
  intro a ha hanu
  change localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ≤
    localNormalizationMeasureDegree R hfield hB π hπ0 hπnu μ a
  rw [← hμ]
  exact localNormalizationMeasureGap_le_degree R hfield hB π hπ0 hπnu μ a ha hanu

/-- Existence of a scalar length. It is not a representation
assertion for every candidate additive length. -/
theorem measureBeta_pos_iff_positiveAdditiveLength
    {h : ℕ} (hh : 0 < h)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R) :
    0 < localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ↔
      HasPositiveAdditiveLength R := by
  constructor
  · exact positiveAdditiveLength_of_measureBeta_pos R hfield hB π hπ0 hπnu
  · rintro ⟨L, δ, hδ, hgap⟩
    exact (measureBeta_pos_iff_linearPowerFactorBound R hfield hB π hπ0 hπnu hh hcond).mpr
      (L.hasLinearPowerFactorBound hδ hgap π hπ0 hπnu)

/-- The actual nonzero conductor version supplies the power depth internally. -/
theorem conductor_measureBeta_pos_iff_positiveAdditiveLength
    (hconductor : ∃ d : K, d ≠ 0 ∧ ∀ b : integralClosure R K, d * (b : K) ∈ R) :
    0 < localNormalizationMeasureBeta R K hfield hB π hπ0 hπnu ↔
      HasPositiveAdditiveLength R := by
  obtain ⟨h, hh, hcond⟩ := exists_localNormalization_power_conductor R hfield hB π hπ0 hπnu hconductor
  exact measureBeta_pos_iff_positiveAdditiveLength R hfield hB π hπ0 hπnu hh hcond

end Local
end HereditaryAtomicity
