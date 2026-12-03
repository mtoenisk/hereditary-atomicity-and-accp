import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidue

/-!
# The leading obstruction of a best Frobenius approximation

An approximation of minimal error in a discrete valuation either has
an error order prime to the characteristic or has a leading residue
outside the Frobenius image. Lifting a root of that residue would give a
strictly better approximation. This uses only the old fraction field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsDedekindDomain

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (v : HeightOneSpectrum A)

/-- A residue equality with an affine representative is equivalent to
positive-order agreement with that representative. -/
theorem boundaryResidue_eq_iff {x : K} (hx : v.valuation K x ≤ 1) (b : A) :
    boundaryResidue v hx = algebraMap A v.asIdeal.ResidueField b ↔
      v.valuation K (algebraMap A K b - x) < 1 := by
  refine ⟨?_, boundaryResidue_eq v hx⟩
  intro h
  obtain ⟨c, hc⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have hc' : v.valuation K (algebraMap A K c - x) < 1 := hc
  have he : algebraMap A v.asIdeal.ResidueField (b-c) = 0 := by
    rw [map_sub, ← boundaryResidue_eq v hx hc', h, sub_self]
  have hdelta := (v.valuation_lt_one_iff_mem (K := K) (b-c)).mpr
    ((Ideal.algebraMap_residueField_eq_zero (I := v.asIdeal)).mp he)
  change v.valuation K (algebraMap A K (b-c)) < 1 at hdelta
  rw [map_sub] at hdelta
  rw [show algebraMap A K b - x =
    (algebraMap A K b - algebraMap A K c) + (algebraMap A K c - x) by ring]
  exact ((v.valuation K).map_add _ _).trans_lt (max_lt hdelta hc')

/-- An optimal root approximation gives an actual old-field obstruction.
If the error order is divisible by the characteristic, normalizing it
produces a non-Frobenius element of the old residue field. -/
theorem obstruction_of_best_frobenius (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {f a : K} (hf : ∀ x : K, x^p ≠ f)
    (hbest : ∀ x : K, v.valuation K (f-a^p) ≤ v.valuation K (f-x^p)) :
    p.Coprime (WithZero.log (v.valuation K (f-a^p))).natAbs ∨
      ∃ (s : K) (hs : v.valuation K (s^p * (f-a^p)) = 1),
        ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hs.le := by
  let V := v.valuation K
  let d := f-a^p
  have hdn : d ≠ 0 := sub_ne_zero.mpr (hf a).symm
  have hvd : V d ≠ 0 := V.ne_zero_iff.mpr hdn
  by_cases h : p.Coprime (WithZero.log (V d)).natAbs
  · exact Or.inl h
  right
  have hnat : p ∣ (WithZero.log (V d)).natAbs := not_not.mp (mt hp.out.coprime_iff_not_dvd.mpr h)
  have hint : (p : ℤ) ∣ WithZero.log (V d) :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hnat)
  obtain ⟨j, hj⟩ := hint
  obtain ⟨s, hsval⟩ := v.valuation_surjective (K := K) (WithZero.exp (-j))
  have hs : V (s^p * d) = 1 := by
    rw [map_mul, map_pow, show V s = WithZero.exp (-j) from hsval,
      ← WithZero.exp_log hvd, ← WithZero.exp_nsmul, ← WithZero.exp_add, hj, WithZero.exp_eq_one]
    simp
  have hsp : V (s^p) ≠ 0 := left_ne_zero_of_mul (show V (s^p) * V d ≠ 0 by
    rw [← map_mul, hs]
    exact one_ne_zero)
  have hs0 : s ≠ 0 := fun hz => hsp (by simp [hz, hp.out.ne_zero])
  refine ⟨s, hs, ?_⟩
  intro x hx
  obtain ⟨b, hb⟩ := v.asIdeal.algebraMap_residueField_surjective x
  have hres : boundaryResidue v hs.le = algebraMap A v.asIdeal.ResidueField (b^p) := by
    rw [map_pow, hb, hx]
  have hclose := (boundaryResidue_eq_iff v hs.le (b^p)).mp hres
  rw [map_pow] at hclose
  have heq : s^p * (f-(a + algebraMap A K b / s)^p) = s^p*d - (algebraMap A K b)^p := by
    dsimp [d]
    rw [add_pow_char, div_pow]
    field_simp [hs0]
    ring
  have hsmaller : V (s^p) * V (f-(a + algebraMap A K b / s)^p) < V (s^p) * V d := by
    rw [← map_mul, heq, ← map_mul, hs, V.map_sub_swap]
    exact hclose
  exact (lt_of_mul_lt_mul_left hsmaller zero_le).not_ge (hbest _)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
