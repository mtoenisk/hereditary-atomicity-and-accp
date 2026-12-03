import HereditaryAtomicity.PrimeCounterexample.DivisorFloor
import Factorization.PrincipalIdeals

/-!
# Pole size, intrinsic units and principal ideals

The small-divisor bound uses the same pole-size budget in every unital subring containing a
fixed element. The characteristic-two construction uses positive pole sizes of the successive ratios to
exhibit a chain of actual principal ideals.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

variable {D : Type*} [CommRing D] [IsDomain D]

/-- A positive-size ratio in each step makes the displayed endpoint ideals
strictly increasing, and gives failure of ACCP in the same domain. -/
theorem endpoint_chain (L : NonnegativeAdditiveLength D) (e t : ℕ → D)
    (he : ∀ i, e i ≠ 0) (ht : ∀ i, 0 < L.degree (t i))
    (hstep : ∀ i, e i = e (i + 1) * t i) :
    StrictMono (fun i => Ideal.span {e i}) ∧ ¬ WfDvdMonoid D := by
  have hnu (i : ℕ) : ¬ IsUnit (t i) := fun h => (ht i).ne' (L.map_unit _ h)
  constructor
  · apply strictMono_nat_of_lt_succ
    intro i
    exact Ideal.span_singleton_lt_span_singleton.mpr ⟨he _, t i, hnu i, hstep i⟩
  · exact Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mpr ⟨e, t, he, hnu, hstep⟩

variable [CharP D 2] [Algebra (ZMod 2) D]

/-- A nonzero element of an actual unital subring which is algebraic over
the prime field in the ambient domain is a unit in the subring. -/
theorem subring_isUnit_of_integral (S : Subring D) (x : S) (hx : x ≠ 0)
    (hc : IsIntegral (ZMod 2) (x : D)) : IsUnit x :=
  PrimeCounterexample.subring_isUnit_of_integral S x hx hc

/-- A positive lower bound on the positive pole sizes of ambient divisors
of one element yields a *single* length bound across all its containing
subrings. Zero-size nonzero elements are algebraic constants. -/
theorem uniform_subring_length_bound (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod 2) x)
    {f : D} (hf : f ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ x : D, x ∣ f → 0 < L.degree x → δ ≤ L.degree x) :
    ∃ N : ℕ, ∀ (S : Subring D) (hmem : f ∈ S) (s : Multiset S),
      (∀ a ∈ s, ¬ IsUnit a) → Associated s.prod (⟨f, hmem⟩ : S) → s.card ≤ N :=
  PrimeCounterexample.uniform_subring_length_bound L hconst hf hδ hfloor

omit [IsDomain D] [CharP D 2] [Algebra (ZMod 2) D] in
/-- A divisor in the small-divisor normal form belongs to the old
stage if the dividend admits none of the later coordinates as a divisor. -/
theorem mem_old_of_avoids_coordinates {ι : Type*} (C : Subring D) (t : ι → D)
    {f g b : D} (s : Finset ι) (a : ι → ℕ) (hb : b ∈ C) (hg : g ∣ f)
    (hform : g = b * ∏ i ∈ s, t i ^ a i)
    (havoid : ∀ i ∈ s, ¬ t i ∣ f) : g ∈ C := by
  classical
  have hzero (i) (hi : i ∈ s) : a i = 0 := by
    by_contra h
    apply havoid i hi
    have hpow : t i ∣ t i ^ a i := dvd_pow_self _ h
    have hprod : t i ∣ ∏ j ∈ s, t j ^ a j :=
      hpow.trans (Finset.dvd_prod_of_mem (fun j => t j ^ a j) hi)
    exact (hform ▸ hprod.mul_left b).trans hg
  rw [hform, Finset.prod_eq_one (fun i hi => by rw [hzero i hi, pow_zero]), mul_one]
  exact hb

/-- Once every small positive-size divisor descends to one fixed normalized
stage, its discrete pole denominator supplies a common bound for all subrings.
The stage and denominator may depend on the particular dividend. -/
theorem uniform_length_bound_of_common_stage (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod 2) x)
    {f : D} (hf : f ≠ 0) (C : Subring D) (d : ℕ) (hd : 0 < d)
    (hdisc : ∀ a : C, (a : D) ≠ 0 → ∃ m : ℕ, L.degree a = (m : ℝ) / d)
    (hsmall : ∀ x : D, x ∣ f → 0 < L.degree x → L.degree x < 1 → x ∈ C) :
    ∃ N : ℕ, ∀ (S : Subring D) (hmem : f ∈ S) (s : Multiset S),
      (∀ a ∈ s, ¬ IsUnit a) → Associated s.prod (⟨f, hmem⟩ : S) → s.card ≤ N := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply uniform_subring_length_bound L hconst hf (δ := 1 / d) (by positivity)
  intro x hdiv hpos
  by_cases hlt : L.degree x < 1
  · obtain ⟨m, hm⟩ := hdisc ⟨x, hsmall x hdiv hpos hlt⟩ (ne_zero_of_dvd_ne_zero hf hdiv)
    change L.degree x = (m : ℝ) / d at hm
    rw [hm] at hpos ⊢
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at hpos)
    exact (div_le_div_iff_of_pos_right hd').mpr (by exact_mod_cast hm1)
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact ((div_le_iff₀ hd').mpr (by simpa using hd1)).trans (le_of_not_gt hlt)

end HereditaryAtomicity.CharTwoCounterexample
