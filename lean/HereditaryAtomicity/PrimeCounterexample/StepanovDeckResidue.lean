import HereditaryAtomicity.PrimeCounterexample.StepanovDeckChart
import HereditaryAtomicity.PrimeCounterexample.StepanovValuation

/-! # Deck transformations of pole spaces and Frobenius at an affine point -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovDeck

open IsDedekindDomain FunctionField FunctionField.Chart Polynomial StepanovPlaces BombieriStepanov
open scoped WithZero RatFunc Polynomial

section Chart

variable {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω]

/-- A geometric Frobenius condition on chart generators holds on the whole
local ring at the kernel of the point, including arbitrary regular fractions. -/
theorem valuation_deck_sub_pow_lt_one (s : A ≃+* A) (τ : K ≃+* K)
    (hτ : ∀ a : A, τ (algebraMap A K a) = algebraMap A K (s a))
    (P : HeightOneSpectrum A) (φ : A →+* Ω) (hker : RingHom.ker φ = P.asIdeal)
    (Q : ℕ) (hφ : ∀ a, φ (s a) = φ a ^ Q) {y : K} (hy : P.valuation K y ≤ 1) :
    P.valuation K (τ y - y ^ Q) < 1 := by
  have hloc : y ∈ HeightOneSpectrum.valuationSubringAtPrime K P := by
    rw [P.valuationSubringAtPrime_eq_valuationSubring]
    exact hy
  obtain ⟨a,b,hb,hyab⟩ := hloc
  change y = algebraMap A K a * (algebraMap A K b)⁻¹ at hyab
  rw [← div_eq_mul_inv] at hyab
  have hbn : b ∉ P.asIdeal := hb
  have hbφ : φ b ≠ 0 := by
    change b ∉ RingHom.ker φ
    simpa only [hker] using hbn
  have hsb : s b ∉ P.asIdeal := by
    rw [← hker]
    change φ (s b) ≠ 0
    rw [hφ]
    exact pow_ne_zero _ hbφ
  have hzero : s a * b ^ Q - s b * a ^ Q ∈ P.asIdeal := by
    rw [← hker]
    change φ _ = 0
    simp only [map_sub, map_mul, map_pow, hφ, mul_comm (φ b ^ Q), sub_self]
  have hbV : P.valuation K (algebraMap A K b) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := K)).mpr hbn
  have hsbV : P.valuation K (algebraMap A K (s b)) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := K)).mpr hsb
  have hb0 : algebraMap A K b ≠ 0 := fun h => by simp [h] at hbV
  have hs0 : algebraMap A K (s b) ≠ 0 := fun h => by simp [h] at hsbV
  rw [hyab, map_div₀, hτ, hτ, div_pow,
    div_sub_div _ _ hs0 (pow_ne_zero Q hb0), map_div₀]
  rw [map_mul, map_pow, hsbV, hbV, one_pow, one_mul, div_one]
  simpa only [map_sub, map_mul, map_pow] using (P.valuation_lt_one_iff_mem (K := K) _).mpr hzero

end Chart

variable (k K : Type*) [Field k] [Field K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance residueRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

theorem placeEquiv_order (σ : K ≃ₐ[k⟮X⟯] K) (P : PlaceA k K) (a : K) :
    placeOrder k K (placeEquiv k K σ P) (σ a) = placeOrder k K P a :=
  congrArg vanishingOrder (placeEquiv_valuation k K σ P a)

/-- A deck transformation transports all the pole spaces based at a point
to those based at the image point, with exactly the same pole allowance. -/
theorem map_poleSpace (σ : K ≃ₐ[k⟮X⟯] K) (P : PlaceA k K) (n : ℕ) {y : K}
    (hy : y ∈ poleSpace (placeOrder k K) P n) :
    σ y ∈ poleSpace (placeOrder k K) (placeEquiv k K σ P) n := by
  refine ⟨(placeEquiv_order k K σ P y).symm ▸ hy.1, ?_⟩
  intro W hW
  obtain ⟨T,rfl⟩ := (placeEquiv k K σ).surjective W
  rw [placeEquiv_order]
  exact hy.2 T fun h => hW (congrArg _ h)

/-- The residue test formulated on the finite normal affine chart yields
the order-one inequality at its actual place in the projective function field. -/
theorem one_le_order_deck_sub_pow {Ω : Type*} [Field Ω] (σ : K ≃ₐ[k⟮X⟯] K)
    (P : HeightOneSpectrum (ringOfIntegers k K)) (φ : ringOfIntegers k K →+* Ω)
    (hker : RingHom.ker φ = P.asIdeal) (Q : ℕ)
    (hφ : ∀ a, φ ((σ.restrictScalars k[X]).mapIntegralClosure a) = φ a ^ Q)
    {y : K} (hy : 0 ≤ placeOrder k K (.inl P) y) :
    1 ≤ placeOrder k K (.inl P) (σ y - y ^ Q) := by
  have h1 : vanishingOrder 1 = 0 := by simp [vanishingOrder]
  change 0 ≤ vanishingOrder (P.valuation K y) at hy
  rw [← h1, vanishingOrder_le_iff] at hy
  let s : ringOfIntegers k K ≃+* ringOfIntegers k K :=
    (σ.restrictScalars k[X]).mapIntegralClosure.toRingEquiv
  have hlt := valuation_deck_sub_pow_lt_one s σ.toRingEquiv (fun _ => rfl) P φ hker Q hφ hy
  have hpos := vanishingOrder_lt_iff.mpr hlt
  rw [h1] at hpos
  change 1 ≤ vanishingOrder (P.valuation K (σ y - y ^ Q))
  generalize hm : vanishingOrder (P.valuation K (σ y - y ^ Q)) = m at *
  cases m with
  | top => exact le_top
  | coe i =>
    have hi : (0 : ℤ) < i := by exact_mod_cast hpos
    exact_mod_cast (show (1 : ℤ) ≤ i by omega)

end HereditaryAtomicity.PrimeCounterexample.StepanovDeck
