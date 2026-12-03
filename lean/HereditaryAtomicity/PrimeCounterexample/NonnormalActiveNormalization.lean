import HereditaryAtomicity.PrimeCounterexample.NonnormalActiveBounds
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization

/-! # Testing divisibility at the first finite stage carrying both functions

An integral cofactor in the union already lies in the normalization of the
finite field containing its numerator and denominator. Thus each switched
sheet can be used immediately, even when its normalized ring is incomparable
with the nonnormal tower union.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial WithZero IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k k[X] Ω]

/-- Divisibility in the union forces divisibility on the finite normalized
curve carrying both functions. -/
theorem dvd_on_normalization_of_union_dvd (D : Subalgebra k Ω)
    (hInt : ∀ c : D, IsIntegral k[X] (c : Ω)) (F : IntermediateField k Ω)
    (t w : D) (ht : (t : Ω) ∈ normalizedInField F) (hw : (w : Ω) ∈ normalizedInField F)
    (hd : t ∣ w) :
    (⟨(t : Ω),ht⟩ : normalizedInField F) ∣ ⟨(w : Ω),hw⟩ := by
  obtain ⟨c,hc⟩ := hd
  by_cases h₀ : (t : Ω)=0
  · have h₁ : (w : Ω)=0 := by rw [hc,Subalgebra.coe_mul,h₀,zero_mul]
    exact ⟨0,Subtype.ext (by simp [h₁])⟩
  have he : (w : Ω) = (t : Ω)*(c : Ω) := congrArg Subtype.val hc
  have hdiv : (c : Ω) = (w : Ω)/(t : Ω) := (eq_div_iff h₀).mpr (by rw [he,mul_comm])
  have hcF : (c : Ω) ∈ F := hdiv ▸ F.div_mem hw.1 ht.1
  exact ⟨⟨(c : Ω),hcF,hInt c⟩,Subtype.ext he⟩

/-- One switched sheet at a finite normalized stage for every sufficiently
late ratio suffices to bound all factorization lengths in every subring. -/
theorem bounded_of_late_normalized_sheet (D : Subalgebra k Ω) (p : ℕ)
    [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]
    (hInt : ∀ c : D, IsIntegral k[X] (c : Ω))
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    (hconst : ∀ a : D, a ≠ 0 → L.degree a=0 → IsIntegral (ZMod p) a)
    {w : D} (hw : w ≠ 0) (hsmall : HasSmallBlockDivisors L k t w)
    (hplaces : ∃ j, ∀ i ≥ j, ∃ F : IntermediateField k Ω,
      ∃ ht' : (t i : Ω) ∈ normalizedInField F, ∃ hw' : (w : Ω) ∈ normalizedInField F,
      ∃ v : Valuation (normalizedInField F) ℤᵐ⁰, (∀ a, v a ≤ 1) ∧ v ⟨_,ht'⟩ < v ⟨_,hw'⟩)
    (S : Subring D) (hmem : w ∈ S) : Factorization.HasBoundedFactorizations (⟨w,hmem⟩ : S) := by
  obtain ⟨j,hj⟩ := hplaces
  apply (hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L t ht hw hsmall ?_).hasBoundedFactorizations
    hw hconst S hmem
  refine ⟨j,fun i hi hd => ?_⟩
  obtain ⟨F,ht',hw',v,hreg,hlt⟩ := hj i hi
  obtain ⟨c,hc⟩ := dvd_on_normalization_of_union_dvd D hInt F (t i) w ht' hw' hd
  rw [hc,map_mul] at hlt
  exact hlt.not_ge (mul_le_of_le_one_right zero_le (hreg c))

/-- The quotient by a terminal power is also tested on its very first
switched sheet. Ramification of the marked old point cancels on the two
orders used to select a common divisor for the tuple. -/
theorem terminal_order_le_on_normalized_sheet (D : Subalgebra k Ω)
    (hInt : ∀ c : D, IsIntegral k[X] (c : Ω)) (F : IntermediateField k Ω)
    (t f : D) (ht : (t : Ω) ∈ normalizedInField F) (hf : (f : Ω) ∈ normalizedInField F)
    (l seed ord e : ℕ) (he : 0 < e) (hd : t^l ∣ f)
    (v : Valuation (normalizedInField F) ℤᵐ⁰) (hreg : ∀ a, v a ≤ 1)
    (hvt : v ⟨_,ht⟩ = WithZero.exp (-(e*seed : ℕ) : ℤ))
    (hvf : v ⟨_,hf⟩ = WithZero.exp (-(e*ord : ℕ) : ℤ)) : l*seed ≤ ord := by
  obtain ⟨c,hc⟩ := dvd_on_normalization_of_union_dvd D hInt F (t^l) f ((normalizedInField F).pow_mem ht l) hf hd
  change (⟨(f : Ω),hf⟩ : normalizedInField F) = ⟨(t : Ω),ht⟩^l*c at hc
  have hle : v ⟨_,hf⟩ ≤ (v ⟨_,ht⟩)^l := by
    rw [hc,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (hreg c)
  rw [hvf,hvt,← WithZero.exp_nsmul,WithZero.exp_le_exp,Int.nsmul_eq_mul,mul_neg,neg_le_neg_iff] at hle
  have hscaled : l*(e*seed) ≤ e*ord := by exact_mod_cast hle
  rw [← Nat.mul_left_comm] at hscaled
  exact Nat.le_of_mul_le_mul_left hscaled he

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
