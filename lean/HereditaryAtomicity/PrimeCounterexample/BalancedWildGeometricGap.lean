import HereditaryAtomicity.PrimeCounterexample.BalancedWildGeometric
import HereditaryAtomicity.PrimeCounterexample.BalancedWildAtPrime

/-! # The attained affine size in the geometric wild case -/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsDedekindDomain HereditaryAtomicity.CharTwoCounterexample

/-- For every sufficiently large balanced prime, the old field supplies
each hypothesis in the wild affine size estimate. A single root
approximation and its fixed loss work for all those primes. -/
theorem eventually_wild_gap_data {A K : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum A) {f : K} {h : ℕ} (hh : 0 < h)
    (hf : ∀ b : K, b^p ≠ f) (hpole : 1 < v.valuation K f)
    (hH : WithZero.log (v.valuation K f) = (p:ℤ)*h) :
    ∃ (a : K) (loss : ℚ), 0 ≤ loss ∧ ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      let d := f^n-(a^n)^p
      6 < L ∧ p < L ∧ h < L ∧
      v.valuation K f ^ (n*n) < v.valuation K d ^ (p*L) ∧
      (p.Coprime (WithZero.log (v.valuation K d)).natAbs ∨
       ∃ (s : K) (hs : v.valuation K (s^p*d) = 1),
       ∀ t : v.asIdeal.ResidueField, t^p ≠ boundaryResidue v hs.le) ∧
      -((WithZero.log (v.valuation K d) : ℤ) : ℚ)/p = -((n:ℚ)*h)+loss ∧
      ((p-1 : ℕ):ℚ)*loss ≤ ((L:ℚ)/2-1)*((n:ℚ)*h/L) := by
  let V := v.valuation K
  obtain ⟨a, ha⟩ := exists_best_frobenius_at_heightOne k v p f hf
  obtain ⟨a, hbest, hcase⟩ : ∃ a : K, (∀ b : K, V (f-a^p) ≤ V (f-b^p)) ∧
      (a = 0 ∨ V (f-a^p) < V f) := by
    by_cases hlt : V (f-a^p) < V f
    · exact ⟨a, ha, Or.inr hlt⟩
    · refine ⟨0, fun b => ?_, Or.inl rfl⟩
      simpa only [zero_pow hp.out.ne_zero, sub_zero] using (le_of_not_gt hlt).trans (ha b)
  have hneq := (hf a).symm
  have hVf := (zero_lt_one.trans hpole).ne'
  have hVr := V.ne_zero_iff.mpr (sub_ne_zero.mpr hneq)
  let R := WithZero.log (V (f-a^p))
  let loss := (((p:ℚ)*h)-(R:ℚ))/p
  have hle := hbest 0
  rw [zero_pow hp.out.ne_zero, sub_zero] at hle
  have hle' := (WithZero.log_le_log hVr hVf).mpr hle
  have hleQ : (R:ℚ) ≤ (p:ℚ)*h := by rw [hH] at hle'; exact_mod_cast hle'
  have hloss : 0 ≤ loss := div_nonneg (sub_nonneg.mpr hleQ) (Nat.cast_nonneg p)
  have hcut : ∃ N : ℕ, ∀ L, N ≤ L → L.Prime →
      let n := smallExponent p L
      V f ^ (n*n) < V (f^n - (a^n)^p) ^ (p*L) := by
    rcases hcase with rfl | hclose
    · refine ⟨7, fun L hL hprime => ?_⟩
      let n := smallExponent p L
      obtain ⟨_, hh, ht, _⟩ := smallExponent_spec hp.out hprime (by omega)
      change 2 * n < p * L at hh
      change p * L < 3 * n at ht
      have hn : 0 < n := by omega
      change V f ^ (n*n) < V (f^n - ((0:K)^n)^p) ^ (p*L)
      simp only [zero_pow hn.ne', zero_pow hp.out.ne_zero, sub_zero, map_pow, ← pow_mul]
      exact pow_lt_pow_right₀ hpole (Nat.mul_lt_mul_of_pos_left (by omega) hn)
    · exact eventually_power_difference_dominates p V hpole hneq hclose
  obtain ⟨T, hT⟩ := hcut
  have hpQ : (0:ℚ) < p := by exact_mod_cast hp.out.pos
  have hHpos : (0:ℚ) < (p:ℚ)*h := mul_pos hpQ (by exact_mod_cast hh)
  obtain ⟨U, hU⟩ := eventually_balanced_loss_room hp.out hHpos (((p-1:ℕ):ℚ)*loss)
  refine ⟨a, loss, hloss, max (max T U) (max 7 (max (p+1) (h+1))), fun L hLN hL => ?_⟩
  let n := smallExponent p L
  have h7 : 6 < L := by omega
  obtain ⟨hc, hh, ht, _⟩ := smallExponent_spec hp.out hL h7
  change (p*L).Coprime n at hc
  change p*L < 3*n at ht
  have hn : 0 < n := by omega
  have hnp := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hval : V (f^n-(a^n)^p) = V (f-a^p) * V f ^ (n-1) := by
    rcases hcase with rfl | hclose
    · simp only [zero_pow hp.out.ne_zero, zero_pow hn.ne', sub_zero, map_pow]
      rw [← pow_succ', Nat.sub_add_cancel hn]
    · exact wild_power_difference_value V p hnp hclose
  have hD : WithZero.log (V (f^n-(a^n)^p)) = R + (n-1:ℕ)*(p:ℤ)*h := by
    rw [hval, WithZero.log_mul hVr (pow_ne_zero _ hVf), WithZero.log_pow, nsmul_eq_mul, hH]
    ring
  refine ⟨h7, by omega, by omega, hT L (by omega) hL, ?_, ?_, ?_⟩
  · rcases obstruction_of_best_frobenius v p hf hbest with ho | ⟨s, hs, hr⟩
    · left
      apply hp.out.coprime_iff_not_dvd.mpr
      intro hx
      have hdiv := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hx)
      change (p:ℤ) ∣ WithZero.log (V (f^n-(a^n)^p)) at hdiv
      rw [hD] at hdiv
      exact hp.out.coprime_iff_not_dvd.mp ho (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
        ((dvd_add_left ((dvd_mul_left (p:ℤ) ((n-1:ℕ):ℤ)).mul_right h)).mp hdiv)))
    · right
      rcases hcase with rfl | hclose
      · have hs' : v.valuation K (s^p*f) = 1 := by simpa only [zero_pow hp.out.ne_zero, sub_zero] using hs
        have hr' : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hs'.le := by
          simpa only [zero_pow hp.out.ne_zero, sub_zero] using hr
        change ∃ t : K, ∃ ht : v.valuation K (t^p*(f^n-((0:K)^n)^p)) = 1,
          ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v ht.le
        simpa only [zero_pow hn.ne', zero_pow hp.out.ne_zero, sub_zero] using
          wild_power_residue_at_leading_term v p hnp hs' hr'
      · obtain ⟨t, ht, _, hr⟩ := wild_power_residue_of_approximation v p hnp hclose hs hr
        exact ⟨t, ht, hr⟩
  · change -(WithZero.log (V (f^n-(a^n)^p)) : ℤ) / (p:ℚ) = -((n:ℚ)*h)+loss
    rw [hD]
    dsimp [loss]
    push_cast [Nat.cast_sub hn]
    field_simp [hpQ.ne']
    ring
  · have hroom := hU L (by omega) hL
    have heq : (n:ℚ)*(p*h)/(p*L) = (n:ℚ)*h/L := by field_simp [hpQ.ne']
    exact hroom.trans_eq (congrArg (fun t : ℚ => ((L:ℚ)/2-1)*t) heq)

/-- For any affine coefficient ring having nonpositive boundary order,
the smaller coordinate attains the sharp new pole size at every actual
prolongation. The cutoff is chosen before the upper field or prime. -/
theorem eventually_greatest_geometric_wild_order {A K R : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing R] [Algebra R K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum A) (f : R) {h : ℕ} (hh : 0 < h)
    (haff : ∀ r : R, algebraMap R K r ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap R K r)))
    (hf : ∀ b : K, b^p ≠ algebraMap R K f) (hpole : 1 < v.valuation K (algebraMap R K f))
    (hH : WithZero.log (v.valuation K (algebraMap R K f)) = (p:ℤ)*h) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {B E : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
        [Module.IsTorsionFree A B] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
        [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
        [Algebra R E] [IsScalarTower R K E] (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[R] E,
        IsGreatest (FactorCover.normalizedBranchOrder A E w ''
          (Set.range φ \ Set.range (algebraMap R E))) (↑(-((n : ℚ)*h/L)) : WithTop ℚ) := by
  obtain ⟨a, loss, hloss, N, hN⟩ := eventually_wild_gap_data k p v hh hf hpole hH
  refine ⟨N, ?_⟩
  intro L hLN hL B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _
  let n := smallExponent p L
  intro _ φ
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨h7, hpL, hhL, hdom, hobs, hgain, hroom⟩ := hN L hLN hL
  obtain ⟨hc, hh', ht, _⟩ := smallExponent_spec hp.out hL h7
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh'
  change p*L < 3*n at ht
  have hsum : p*L-n+n=p*L := by omega
  apply greatest_wild_order_at_prime v w p f hL hpL hh hhL (by omega) (by omega) (by omega)
    hsum hc haff hpole hH (a^n) φ ?_ hobs loss hloss hgain hroom
  rw [hsum]
  exact hdom

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
