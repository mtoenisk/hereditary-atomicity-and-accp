import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSize
import HereditaryAtomicity.PrimeCounterexample.BalancedWildCurveBranch

/-! # Sharp balanced orders on the actual function field of a curve

The p-basis approximation uses finite generation of the function field.
No presentation of the boundary valuation ring over the constant field
is needed for the finite-stage bound.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open BalancedCover CharTwoCounterexample IsDedekindDomain

/-- For every sufficiently large balanced prime, the old field supplies
each hypothesis in the wild affine size estimate. A single root
approximation and its fixed loss work for all those primes. -/
private theorem curve_wild_gap_data {A K : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [Algebra.EssFiniteType k K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k] [CharP K p]
    (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum A) {f : K} {h : ℕ} (hh : 0 < h)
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
  have hdiv : p ∣ (WithZero.log (V f)).natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hH ▸ dvd_mul_right (p:ℤ) (h:ℤ)))
  obtain ⟨a,hclose,hobs⟩ := exists_curve_pole_approximation p htr v
    (fun he => let ⟨b,hb⟩ := (CharP.mem_pthPowers K p _).mp he; hf b hb) hpole hdiv
  have hneq := (hf a).symm
  have hVf := (zero_lt_one.trans hpole).ne'
  have hVr := V.ne_zero_iff.mpr (sub_ne_zero.mpr hneq)
  let R := WithZero.log (V (f-a^p))
  let loss := (((p:ℚ)*h)-(R:ℚ))/p
  have hle' := (WithZero.log_le_log hVr hVf).mpr hclose.le
  have hleQ : (R:ℚ) ≤ (p:ℚ)*h := by rw [hH] at hle'; exact_mod_cast hle'
  have hloss : 0 ≤ loss := div_nonneg (sub_nonneg.mpr hleQ) (Nat.cast_nonneg p)
  obtain ⟨T,hT⟩ := eventually_power_difference_dominates p V hpole hneq hclose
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
  have hval := wild_power_difference_value V p hnp hclose
  have hD : WithZero.log (V (f^n-(a^n)^p)) = R + (n-1:ℕ)*(p:ℤ)*h := by
    rw [hval, WithZero.log_mul hVr (pow_ne_zero _ hVf), WithZero.log_pow, nsmul_eq_mul, hH]
    ring
  refine ⟨h7, by omega, by omega, hT L (by omega) hL, ?_, ?_, ?_⟩
  · left
    apply hp.out.coprime_iff_not_dvd.mpr
    intro hx
    have hdiv' := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hx)
    change (p:ℤ) ∣ WithZero.log (V (f^n-(a^n)^p)) at hdiv'
    rw [hD] at hdiv'
    exact hobs (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((dvd_add_left ((dvd_mul_left (p:ℤ) ((n-1:ℕ):ℤ)).mul_right h)).mp hdiv')))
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
private theorem curve_wild_greatest {A K R : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [Algebra.EssFiniteType k K] [CommRing R] [Algebra R K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k] [CharP K p]
    (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum A) (f : R) {h : ℕ} (hh : 0 < h)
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
  obtain ⟨a, loss, hloss, N, hN⟩ := curve_wild_gap_data k p htr v hh hf hpole hH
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

/-- The exact order on every affine realization at the selected degree. -/
def SharpCurveAt {V K A : Type} [CommRing V] [IsDedekindDomain V] [Field K]
    [Algebra V K] [IsFractionRing V K] [CommRing A] [Algebra A K]
    (v : HeightOneSpectrum V) (f : A) (p L H : ℕ) : Prop :=
  ∀ {W E : Type} [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W]
        [Module.IsTorsionFree V W] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
        [Algebra A E] [IsScalarTower A K E] (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[A] E,
        IsGreatest (FactorCover.normalizedBranchOrder V E w ''
          (Set.range φ \ Set.range (algebraMap A E))) (↑(-((n : ℚ)*H/(p*L))) : WithTop ℚ)

/-- In either characteristic-divisibility case, a geometric boundary
prime supplies the sharp order at every actual prolongation of every
sufficiently large balanced cover. The cutoff is chosen downstairs. -/
theorem eventually_sharp_curve_order {V K A : Type*} (k : Type*) [Field k]
    [CommRing V] [IsDedekindDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Algebra k K] [Algebra.EssFiniteType k K] [CommRing A] [Algebra A K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k] [CharP K p]
    (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum V) (f : A) {H : ℕ}
    (haff : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap A K a)))
    (hf : ∀ b : K, b^p ≠ algebraMap A K f) (hpole : 1 < v.valuation K (algebraMap A K f))
    (hH : WithZero.log (v.valuation K (algebraMap A K f)) = (H:ℤ)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {W E : Type*} [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W]
        [Module.IsTorsionFree V W] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
        [Algebra A E] [IsScalarTower A K E] (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[A] E,
        IsGreatest (FactorCover.normalizedBranchOrder V E w ''
          (Set.range φ \ Set.range (algebraMap A E))) (↑(-((n : ℚ)*H/(p*L))) : WithTop ℚ) := by
  by_cases hdiv : p ∣ H
  · obtain ⟨h, rfl⟩ := hdiv
    have hpos : 0 < (v.valuation K (algebraMap A K f)).log := by
      simpa using (WithZero.log_lt_log one_ne_zero (zero_lt_one.trans hpole).ne').mpr hpole
    have hh : 0 < h := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hH
      omega
    obtain ⟨N,hN⟩ := curve_wild_greatest k p htr v f hh haff hf hpole
      (by simpa only [Nat.cast_mul] using hH)
    refine ⟨N, ?_⟩
    intro L hLN hL W E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ
    have h := hN L hLN hL w φ
    convert h using 2
    push_cast
    field_simp [(show (p:ℚ) ≠ 0 by exact_mod_cast hp.out.ne_zero)]
    rfl
  · refine ⟨max 7 (H+1), ?_⟩
    intro L hLN hL W E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ
    let u := FactorCover.normalizedBranchOrder V E w
    have hold (x : K) (hx : x ≠ 0) : ∃ d : ℤ, u (algebraMap K E x) = ↑(d:ℚ) :=
      ⟨_, FactorCover.normalizedBranchOrder_restrict v w hx⟩
    have hcoeff (a : A) (ha : algebraMap A E a ≠ 0) : u (algebraMap A E a) ≤ 0 := by
      rw [IsScalarTower.algebraMap_apply A K E] at ha ⊢
      have h0 := ((algebraMap K E).injective.ne_iff' (map_zero _)).mp ha
      rw [show u = _ from rfl, FactorCover.normalizedBranchOrder_restrict v w h0,
        ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact_mod_cast neg_nonpos.mpr (haff a h0)
    have hf0 := (v.valuation K).ne_zero_iff.mp (zero_lt_one.trans hpole).ne'
    have h := balanced_greatest_new_order u hold hcoeff f hp.out hL (by omega) hdiv (by omega) φ (by
      rw [IsScalarTower.algebraMap_apply A K E, show u = _ from rfl,
        FactorCover.normalizedBranchOrder_restrict v w hf0, hH]
      simp)
    simpa only [mul_neg, neg_div] using h

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
