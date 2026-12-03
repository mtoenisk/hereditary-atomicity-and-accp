import HereditaryAtomicity.PrimeCounterexample.BalancedWildApprox
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidue

/-! # The residue obstruction for a powered Frobenius approximation

An old unit with non-Frobenius residue can be used in the degree-`p`
calculation after taking the balanced exponent. When the leading term of the
input was removed, the new normalization has exactly the old remainder's residue.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsDedekindDomain

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (v : HeightOneSpectrum A)

/-- Integral fractions at distance less than one have the same boundary residue. -/
theorem boundaryResidue_congr_of_close {x y : K} (hx : v.valuation K x ≤ 1)
    (hy : v.valuation K y ≤ 1) (hxy : v.valuation K (x - y) < 1) :
    boundaryResidue v hx = boundaryResidue v hy := by
  obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have hb' : v.valuation K (algebraMap A K b - x) < 1 := hb
  rw [boundaryResidue_eq v hx hb']
  symm
  apply boundaryResidue_eq
  rw [show algebraMap A K b - y = (algebraMap A K b - x) + (x-y) by abel]
  exact (v.valuation K).map_add_lt hb' hxy

/-- A leading coefficient which is a `p`th power gets absorbed into the new
normalizer, giving the same residue for the new remainder. -/
private theorem rescale_leading {d d' c s : K} {p : ℕ} (hp : p ≠ 0) (hc : c ≠ 0)
    (hs : v.valuation K (s ^ p * d) = 1)
    (hlead : v.valuation K (d' - d * c ^ p) < v.valuation K d') :
    ∃ (t : K) (ht : v.valuation K (t ^ p * d') = 1),
      boundaryResidue v ht.le = boundaryResidue v hs.le := by
  let V := v.valuation K
  let t := s / c
  have heq : t ^ p * (d * c ^ p) = s ^ p * d := by
    calc
      _ = (t * c) ^ p * d := by rw [mul_pow]; ring
      _ = _ := by rw [show t * c = s from div_mul_cancel₀ _ hc]
  have hval : V (d * c ^ p) = V d' :=
    V.map_eq_of_sub_lt (by rw [V.map_sub_swap]; exact hlead)
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz, zero_pow hp] at hs
  have htpos : 0 < V (t ^ p) := V.pos_iff.mpr (pow_ne_zero _ (div_ne_zero hs0 hc))
  have ht : V (t ^ p * d') = 1 := by
    rw [map_mul, ← hval, ← map_mul, heq]
    exact hs
  refine ⟨t, ht, boundaryResidue_congr_of_close v ht.le hs.le ?_⟩
  change V (t ^ p * d' - s ^ p * d) < 1
  rw [← heq, ← mul_sub, map_mul, ← ht, map_mul]
  exact mul_lt_mul_of_pos_left hlead htpos

/-- When `f-a^p` has higher order than `f`, normalizing the powered
difference by the indicated new scalar preserves the original non-Frobenius
residue. This is the improving-approximation residue case of the balanced-cover calculation. -/
theorem wild_power_residue_of_approximation (p : ℕ) [Fact p.Prime] [CharP K p]
    {f a s : K} {n : ℕ} (hn : ¬ p ∣ n) (hclose : v.valuation K (f - a ^ p) < v.valuation K f)
    (hs : v.valuation K (s ^ p * (f - a ^ p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hs.le) :
    ∃ (t : K) (ht : v.valuation K (t ^ p * (f^n - (a^n)^p)) = 1),
      boundaryResidue v ht.le = boundaryResidue v hs.le ∧
      ∀ x : v.asIdeal.ResidueField, x ^ p ≠ boundaryResidue v ht.le := by
  have hp : p.Prime := Fact.out
  have hrem : f ≠ a ^ p := by intro h; simp [h] at hs
  have ha : a ≠ 0 := by rintro rfl; simp [zero_pow hp.ne_zero] at hclose
  have hnK : (n : K) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff K p n).mp h)
  obtain ⟨t, ht, hsame⟩ := rescale_leading v hp.ne_zero (mul_ne_zero hnK (pow_ne_zero _ ha)) hs
    (wild_power_difference_leading (v.valuation K) p hn hclose hrem)
  exact ⟨t, ht, hsame, fun x => hsame ▸ hres x⟩

/-- If the input's leading residue itself supplies the obstruction, raising
the old normalizer to `n` preserves the non-Frobenius property. -/
theorem wild_power_residue_at_leading_term (p : ℕ) [Fact p.Prime] {f s : K} {n : ℕ}
    (hn : ¬ p ∣ n) (hs : v.valuation K (s ^ p * f) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x ^ p ≠ boundaryResidue v hs.le) :
    ∃ (t : K) (ht : v.valuation K (t ^ p * f ^ n) = 1),
      ∀ x : v.asIdeal.ResidueField, x ^ p ≠ boundaryResidue v ht.le := by
  have heq : (s ^ n) ^ p * f ^ n = (s ^ p * f) ^ n := by rw [mul_pow, pow_right_comm]
  have ht : v.valuation K ((s ^ p * f) ^ n) = 1 := by rw [map_pow, hs, one_pow]
  refine ⟨s ^ n, heq ▸ ht, ?_⟩
  intro x hx
  have hres' : boundaryResidue v (show v.valuation K ((s ^ n) ^ p * f ^ n) ≤ 1 from heq ▸ ht.le) =
      (boundaryResidue v hs.le) ^ n := by
    simp only [heq]
    exact boundaryResidue_pow v hs.le n ht.le
  exact not_prime_root_of_coprime_power (Fact.out : p.Prime)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn).symm hres x (hx.trans hres')

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
