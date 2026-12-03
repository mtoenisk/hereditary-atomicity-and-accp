import HereditaryAtomicity.PrimeCounterexample.StepanovValuation

/-! # Frobenius congruences at all places whose degree divides the extension degree -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovPlaces

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc WithZero

private theorem valuation_sub_pow_lt_one {A K : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (P : HeightOneSpectrum A) (N : ℕ)
    (hN : ∀ a : A ⧸ P.asIdeal, a ^ N = a) {f : K} (hf : P.valuation K f ≤ 1) :
    P.valuation K (f - f ^ N) < 1 := by
  let v := P.valuation K
  let O := v.valuationSubring
  let red := IsLocalRing.residue O
  let x : O := ⟨f, hf⟩
  obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer hf 1
  let y : O := ⟨algebraMap A K a, P.valuation_le_one _⟩
  have hred : red y = red x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr ha)
  have hmem : a - a ^ N ∈ P.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_sub, map_pow, hN, sub_self]
  have hy : red y = red y ^ N := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_sub]
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply v.mem_maximalIdeal_iff.mpr
    have h := (P.valuation_lt_one_iff_mem (K := K) (a - a ^ N)).mpr hmem
    change P.valuation K ((algebraMap A K a) - (algebraMap A K a) ^ N) < 1
    simpa only [map_sub, map_pow] using h
  have hz : red (x - x ^ N) = 0 := by rw [map_sub, map_pow, ← hred, ← hy, sub_self]
  exact v.mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)

private theorem quotient_pow_card_degree {k A : Type*} [Field k] [Fintype k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] (P : HeightOneSpectrum A)
    [FiniteDimensional k (A ⧸ P.asIdeal)] {ν : ℕ} (h : Module.finrank k (A ⧸ P.asIdeal) ∣ ν)
    (a : A ⧸ P.asIdeal) : a ^ Fintype.card k ^ ν = a := by
  let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field _
  let : Fintype (A ⧸ P.asIdeal) := Module.fintypeOfFintype (Module.finBasis k _)
  obtain ⟨j, rfl⟩ := h
  rw [pow_mul, ← Module.card_eq_pow_finrank (K := k) (V := A ⧸ P.asIdeal)]
  exact FiniteField.pow_card_pow j a

variable (k K : Type*) [Field k] [Field K] [Fintype k] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance frobeniusChartRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Reduction modulo any place of degree dividing ν is fixed by the
q^ν-Frobenius. This allows all degree-dividing places to be counted on
one function field, including places over infinity. -/
theorem one_le_placeOrder_sub_pow (P : PlaceA k K) (ν : ℕ) (h : placeDegree k K P ∣ ν)
    {f : K} (hf : 0 ≤ placeOrder k K P f) :
    1 ≤ placeOrder k K P (f - f ^ Fintype.card k ^ ν) := by
  have hone : vanishingOrder 1 = 0 := by simp [vanishingOrder]
  have hv : placeValuation k K P f ≤ 1 := vanishingOrder_le_iff.mp (hone.symm ▸ hf)
  have ht : placeValuation k K P (f - f ^ Fintype.card k ^ ν) < 1 := by
    rcases P with w | w
    · exact valuation_sub_pow_lt_one w _ (quotient_pow_card_degree w h) hv
    · exact valuation_sub_pow_lt_one w _ (quotient_pow_card_degree w h) hv
  have hp : 0 < placeOrder k K P (f - f ^ Fintype.card k ^ ν) :=
    hone ▸ vanishingOrder_lt_iff.mpr ht
  generalize placeOrder k K P (f - f ^ Fintype.card k ^ ν) = z at *
  induction z with
  | top => exact le_top
  | coe n =>
    change ((1 : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ)
    exact WithTop.coe_le_coe.mpr (Int.add_one_le_of_lt (WithTop.coe_lt_coe.mp hp))

end HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
