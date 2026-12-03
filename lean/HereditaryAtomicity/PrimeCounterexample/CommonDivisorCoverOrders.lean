import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import Mathlib.RingTheory.Valuation.Basic

/-! # Selecting an endpoint power and bounding its minimizing residual -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

/-- Choose a single endpoint power for every entry at every marked point.
At a minimizing point the residual has order less than the order of the seed.
Any terminal exponent dividing the minimizing entry after ramification is
bounded by the same power, independently of the ramification index. -/
theorem exists_endpoint_exponent {ι κ : Type*} (F : Set ι) (P : Set κ)
    (hF : F.Nonempty) (hP : P.Nonempty) (ord : ι → κ → ℕ) (z : κ → ℕ)
    (hz : ∀ v ∈ P, 0 < z v) :
    ∃ k : ℕ, (∀ f ∈ F, ∀ v ∈ P, k * z v ≤ ord f v) ∧
      ∃ f ∈ F, ∃ v ∈ P,
        ord f v - k * z v < z v ∧
        (∀ e l r : ℕ, 0 < e → 0 < l → r ∣ l →
          l * (e * z v) ≤ e * ord f v → r ≤ k) ∧
        (∀ e : ℕ, 0 < e → e * ord f v - e * (k * z v) < e * z v) := by
  classical
  obtain ⟨f,hf⟩ := hF
  obtain ⟨v,hv⟩ := hP
  let E (k : ℕ) := ∃ f ∈ F, ∃ v ∈ P, ord f v / z v = k
  have hE : ∃ k, E k := ⟨_,f,hf,v,hv,rfl⟩
  let k := Nat.find hE
  obtain ⟨f₀,hf₀,v₀,hv₀,hm⟩ := Nat.find_spec hE
  have hmin (x : ι) (hx : x ∈ F) (u : κ) (hu : u ∈ P) : k * z u ≤ ord x u :=
    (Nat.le_div_iff_mul_le (hz u hu)).mp (Nat.find_min' hE ⟨x,hx,u,hu,rfl⟩)
  have hres : ord f₀ v₀ - k * z v₀ < z v₀ := by
    have hs := Nat.mod_add_div (ord f₀ v₀) (z v₀)
    rw [hm, Nat.mul_comm (z v₀)] at hs
    have hrem := Nat.mod_lt (ord f₀ v₀) (hz v₀ hv₀)
    change ord f₀ v₀ - Nat.find hE * z v₀ < z v₀
    omega
  refine ⟨k,hmin,f₀,hf₀,v₀,hv₀,hres,?_,?_⟩
  · intro e l r he hl hrl hle
    rw [Nat.mul_left_comm] at hle
    have hdiv := (Nat.le_div_iff_mul_le (hz v₀ hv₀)).mpr (Nat.le_of_mul_le_mul_left hle he)
    exact (Nat.le_of_dvd hl hrl).trans (hdiv.trans_eq hm)
  · intro e he
    rw [← Nat.mul_sub]
    exact Nat.mul_lt_mul_of_pos_left hres he

open scoped WithZero

/-- If a valuation at a marked lift rules out each sufficiently late ratio,
the small-block estimate bounds all factorizations in every subring
containing the given element. The valuation may vary with the ratio. -/
theorem bounded_of_late_ratio_valuations {D : Type*} [CommRing D] [IsDomain D]
    (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    (hconst : ∀ a : D, a ≠ 0 → L.degree a = 0 → IsIntegral (ZMod p) a)
    {w : D} (hw : w ≠ 0) (hsmall : HasSmallBlockDivisors L (ZMod p) t w)
    (hlifts : ∃ j, ∀ i ≥ j, ∃ v : Valuation D ℤᵐ⁰, (∀ c, v c ≤ 1) ∧ v (t i) < v w)
    (S : Subring D) (hmem : w ∈ S) : Factorization.HasBoundedFactorizations (⟨w,hmem⟩ : S) := by
  obtain ⟨j,hj⟩ := hlifts
  apply (hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L t ht hw hsmall ?_).hasBoundedFactorizations
    hw hconst S hmem
  refine ⟨j, fun i hi ⟨c,hc⟩ => ?_⟩
  obtain ⟨v,hc₁,hlt⟩ := hj i hi
  rw [hc, map_mul] at hlt
  exact hlt.not_ge (mul_le_of_le_one_right zero_le (hc₁ c))

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
