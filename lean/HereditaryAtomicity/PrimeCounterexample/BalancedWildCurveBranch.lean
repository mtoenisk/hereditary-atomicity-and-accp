import HereditaryAtomicity.PrimeCounterexample.BalancedWildCutoff
import HereditaryAtomicity.PrimeCounterexample.BalancedWildCurve
import HereditaryAtomicity.PrimeCounterexample.BalancedWild
import HereditaryAtomicity.CharTwoCounterexample.EvenRamification

/-! # Large-prime wild branches on a one-variable function field

A global approximation whose error has order prime to the characteristic is
chosen once for the input. The growing balanced exponents force its powered
error to dominate the remaining coordinate term.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain
open HereditaryAtomicity.CharP AffinePerfection
open scoped WithZero

private theorem additiveOrder_apply {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) :
    integerAdditiveOrder v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  classical
  change (if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)) = _
  simp [hx]

/-- At a curve pole of order divisible by the characteristic, one correction
supplies an error strictly smaller in value with order prime to the characteristic. -/
theorem exists_curve_pole_approximation {k K A : Type*} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP K p]
    [Algebra.EssFiniteType k K] [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum A)
    {f : K} (hf : f ∉ pthPowers K p) (hpole : 1 < v.valuation K f)
    (hdiv : p ∣ (WithZero.log (v.valuation K f)).natAbs) :
    ∃ a : K, v.valuation K (f-a^p) < v.valuation K f ∧
      ¬ p ∣ (WithZero.log (v.valuation K (f-a^p))).natAbs := by
  let V := v.valuation K
  have hf0 : f ≠ 0 := V.ne_zero_iff.mp (zero_lt_one.trans hpole).ne'
  have hpd : (p : ℤ) ∣ WithZero.log (V f) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdiv)
  obtain ⟨π, hπ⟩ := EvenRamification.exists_order_one K v
  obtain ⟨a, r, hr, hgt, hndiv⟩ := exists_coprime_order_frobenius_remainder hp.out htr
    (integerAdditiveOrder V) hπ hf (additiveOrder_apply V hf0) (dvd_neg.mpr hpd)
  have hneq : f ≠ a^p := fun heq => hf ((mem_pthPowers K p f).mpr ⟨a, heq.symm⟩)
  have hr0 := V.ne_zero_iff.mpr (sub_ne_zero.mpr hneq)
  rw [additiveOrder_apply V (sub_ne_zero.mpr hneq), WithTop.coe_inj] at hr
  have hclose : V (f-a^p) < V f := (WithZero.log_lt_log hr0 (V.ne_zero_iff.mpr hf0)).mp (by omega)
  refine ⟨a, hclose, fun h => hndiv ?_⟩
  rw [← hr]
  exact dvd_neg.mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

/-- A global correction whose error has order prime to the characteristic
forces total ramification at the specified pole for all sufficiently large
auxiliary primes. No restriction on transcendence degree is needed. -/
theorem eventually_branch_of_seed_order {K A Ω : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (v : HeightOneSpectrum A) {f a : K}
    (hpole : 1 < v.valuation K f) (hclose : v.valuation K (f-a^p) < v.valuation K f)
    (hdiv : p ∣ (WithZero.log (v.valuation K f)).natAbs)
    (hobs : ¬ p ∣ (WithZero.log (v.valuation K (f-a^p))).natAbs) :
    ∃ N : ℕ, ∀ L, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
        Nonempty (FactorCover.Ring f (p*L-n) n ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
           w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1 ∧
           ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  let H := (WithZero.log (v.valuation K f)).natAbs
  let V := v.valuation K
  have hneq : f ≠ a ^ p := fun h => hobs (by simp [h])
  obtain ⟨T, hT⟩ := eventually_power_difference_dominates p V hpole hneq hclose
  refine ⟨max T (max 7 (max (H+1) (p+1))), fun L hLT hL => ?_⟩
  let n := smallExponent p L
  obtain ⟨hc, hh, _, _⟩ := smallExponent_spec hp.out hL (by omega)
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  have hn : 0 < n := by
    have := (smallExponent_spec hp.out hL (by omega)).2.2.1
    change p*L < 3*n at this
    omega
  have hsum : p*L-n+n = p*L := by omega
  have hnp := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hmp : ¬p ∣ p*L-n := by
    intro hd
    apply hnp
    apply (Nat.dvd_add_right hd).mp
    rw [hsum]
    exact dvd_mul_right p L
  have hlogpos := (WithZero.log_lt_log one_ne_zero (zero_lt_one.trans hpole).ne').mpr hpole
  rw [WithZero.log_one] at hlogpos
  have hH : 0 < H := Int.natAbs_pos.mpr hlogpos.ne'
  have hLc : L.Coprime (n*H) := Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hc).2,
    hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hH (by omega))⟩
  have hdom := hT L (by omega) hL
  have hpd : (p : ℤ) ∣ WithZero.log (V f) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdiv)
  have ho : p.Coprime (WithZero.log (V (f^n - (a^n)^p))).natAbs := by
    apply hp.out.coprime_iff_not_dvd.mpr
    intro hx
    have hh := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hx)
    rw [wild_power_difference_value V p hnp hclose, WithZero.log_mul
      (V.ne_zero_iff.mpr (sub_ne_zero.mpr hneq)) (pow_ne_zero _ (zero_lt_one.trans hpole).ne'),
      WithZero.log_pow, nsmul_eq_mul] at hh
    exact hobs (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((dvd_add_left (dvd_mul_of_dvd_right hpd _)).mp hh)))
  exact exists_branch_of_order_obstruction (Ω := Ω) (a := a^n) p v (by omega) hn hmp
    hsum hL.pos (hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.out.pos (by omega)))
    hpole hLc (by
      change V f ^ (n*n) < V (f^n - (a^n)^p) ^ (p*L - n + n)
      rw [hsum]
      exact hdom) ho

/-- In every prime characteristic, every primitive function with a pole on
a curve over a perfect field gives the full balanced-cover field degree at
that pole for all sufficiently large auxiliary primes. The unique branch
has total ramification and unchanged residue field degree. -/
theorem eventually_full_degree_curve_branch {k K A Ω : Type*} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP K p]
    [Algebra.EssFiniteType k K] [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum A) {f : K}
    (hf : f ∉ pthPowers K p) (hpole : 1 < v.valuation K f) :
    ∃ N : ℕ, ∀ L, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
        Nonempty (FactorCover.Ring f (p*L-n) n ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
           w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1 ∧
           ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  let H := (WithZero.log (v.valuation K f)).natAbs
  by_cases hdiv : p ∣ H
  · obtain ⟨a, hclose, hobs⟩ := exists_curve_pole_approximation p htr v hf hpole hdiv
    exact eventually_branch_of_seed_order (Ω := Ω) (a := a) p v hpole hclose hdiv hobs
  · exact ⟨max 7 (H+1), fun L hLT hL =>
      exists_branch_of_pole_order (Ω := Ω) p v hpole L hL (by omega) hdiv (by omega)⟩

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
