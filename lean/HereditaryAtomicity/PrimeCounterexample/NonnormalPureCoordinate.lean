import HereditaryAtomicity.PrimeCounterexample.NonnormalPureGap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Pure-step coordinates with simple zeros at the marked branches -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped WithZero
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- A discrete boundary with full value group has an affine numerator or
denominator whose pole order is prime to the characteristic. -/
theorem exists_affine_pole_not_dvd (p : ℕ) (hp : p.Prime) (v : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) : ∃ a : A, a ≠ 0 ∧ ¬ (p : ℤ) ∣ (v (algebraMap A K a)).log := by
  obtain ⟨x,hx⟩ := hv (WithZero.exp 1)
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A := A) x
  have hb' : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hx' : x ≠ 0 := fun h => WithZero.exp_ne_zero (hx.symm.trans (h ▸ v.map_zero))
  have ha' : algebraMap A K a ≠ 0 := by
    intro h
    exact hx' (by simpa [h] using he.symm)
  have ha : a ≠ 0 := fun h => ha' (h ▸ map_zero _)
  by_contra! h
  have hdiv := dvd_sub (h a ha) (h b (nonZeroDivisors.ne_zero hb))
  have hvx : (v (algebraMap A K a)).log - (v (algebraMap A K b)).log = 1 := by
    rw [← WithZero.log_div (v.ne_zero_iff.mpr ha') (v.ne_zero_iff.mpr hb'),← map_div₀,he,hx]
    simp
  rw [hvx] at hdiv
  exact hp.not_dvd_one (by exact_mod_cast hdiv)

/-- Each marked normalized stalk has a uniformizer coming from the affine order. -/
theorem exists_affine_marked_uniformizer (q : Ideal A) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] :
    ∃ a : A, Prime (algebraMap A (Localization.AtPrime q) a) := by
  let V := Localization.AtPrime q
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_prime V
  obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj q.primeCompl π
  exact ⟨a,he ▸ (associated_mul_unit_right π _ (IsLocalization.map_units V s)).prime hπ⟩

/-- A perturbation in the square of the marked ideal preserves a simple zero. -/
theorem prime_at_mark_of_congr_mod_sq (q : Ideal A) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] {a w : A}
    (ha : Prime (algebraMap A (Localization.AtPrime q) a)) (hw : w-a ∈ q^2) :
    Prime (algebraMap A (Localization.AtPrime q) w) := by
  let V := Localization.AtPrime q
  let π := algebraMap A V a
  have h : algebraMap A V (w-a) ∈ (q^2).map (algebraMap A V) := Ideal.mem_map_of_mem _ hw
  rw [Ideal.map_pow,Localization.AtPrime.map_eq_maximalIdeal,ha.irreducible.maximalIdeal_eq,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨t,ht⟩ := h
  have he : algebraMap A V w = π*(1+π*t) := by
    change algebraMap A V w = algebraMap A V a*(1+algebraMap A V a*t)
    rw [map_sub] at ht
    linear_combination ht
  have hu : IsUnit (1+π*t) := by
    by_contra hn
    have hm : π*t ∈ IsLocalRing.maximalIdeal V :=
      (IsLocalRing.maximalIdeal V).mul_mem_right _ (show π ∈ IsLocalRing.maximalIdeal V from ha.not_isUnit)
    exact (inferInstance : (IsLocalRing.maximalIdeal V).IsMaximal).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using (IsLocalRing.maximalIdeal V).sub_mem (show 1+π*t ∈ IsLocalRing.maximalIdeal V from hn) hm))
  rw [he]
  exact (associated_mul_unit_right π _ hu).prime ha

/-- The affine order contains a single element giving simple first jets at
all of its finitely many marked discrete valuation rings. -/
theorem exists_simultaneous_marked_uniformizer {ι : Type*} [Finite ι] (q : ι → Ideal A)
    [∀ i, (q i).IsMaximal] [∀ i, IsDiscreteValuationRing (Localization.AtPrime (q i))]
    (hq : Function.Injective q) : ∃ w : A, ∀ i, Prime (algebraMap A (Localization.AtPrime (q i)) w) := by
  classical
  choose a ha using fun i => exists_affine_marked_uniformizer (q i)
  have hcop (i j : ι) (hne : i ≠ j) : IsCoprime (q i) (q j) := by
    apply Ideal.coprime_of_no_prime_ge
    intro Q hi hj hQ
    exact hne (hq (((inferInstance : (q i).IsMaximal).eq_of_le hQ.ne_top hi).trans
      ((inferInstance : (q j).IsMaximal).eq_of_le hQ.ne_top hj).symm))
  obtain ⟨w,hw⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => q i^2)
    (fun {i j} h => (hcop i j h).pow) a
  exact ⟨w,fun i => prime_at_mark_of_congr_mod_sq (q i) (ha i) (hw i)⟩

/-- Start with simultaneous affine jets and add a high power of an actual
function in their squares. The resulting boundary order is arbitrarily
large and still prime to the characteristic. -/
theorem exists_pure_coordinate_with_marked_jets (p : ℕ) (hp : p.Prime)
    (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (hpos : ∀ a : A, a ≠ 0 → 0 ≤ (v (algebraMap A K a)).log)
    {ι : Type*} [Finite ι] (q : ι → Ideal A) [∀ i, (q i).IsMaximal]
    [∀ i, IsDiscreteValuationRing (Localization.AtPrime (q i))] (hq : Function.Injective q)
    (z : A) (hz : z ≠ 0) (hzq : ∀ i, z ∈ q i) (cutoff : ℤ) :
    ∃ w : A, cutoff < (v (algebraMap A K w)).log ∧ ¬(p : ℤ) ∣ (v (algebraMap A K w)).log ∧
      ∀ i, Prime (algebraMap A (Localization.AtPrime (q i)) w) := by
  obtain ⟨w₀,hw₀⟩ := exists_simultaneous_marked_uniformizer q hq
  obtain ⟨a,ha,hpa⟩ := exists_affine_pole_not_dvd (A := A) p hp v hv
  let g := z^p*a
  let pole (b : A) := (v (algebraMap A K b)).log
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) ha
  have hlog : pole g = (p : ℤ)*pole z + pole a := by
    change (v (algebraMap A K (z^p*a))).log = _
    rw [map_mul,map_pow,map_mul,map_pow,WithZero.log_mul
      (pow_ne_zero _ (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hz)))
      (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)),WithZero.log_pow,Int.nsmul_eq_mul]
  have hpg : ¬(p : ℤ) ∣ pole g := by
    rw [hlog]
    exact fun h => hpa ((dvd_add_right (dvd_mul_right (p : ℤ) (pole z))).mp h)
  have hgp : 0 < pole g := lt_of_le_of_ne (hpos g hg) (fun he => hpg (he ▸ dvd_zero _))
  obtain ⟨N,hN⟩ := exists_nat_gt (max cutoff (pole w₀))
  let M := p*N+1
  have hM : 0<M := Nat.succ_pos _
  have hlarge : (N : ℤ) < (M : ℤ)*pole g := by
    have hN' : N < M := by dsimp [M]; nlinarith [hp.one_lt]
    exact (show (N : ℤ)<M by exact_mod_cast hN').trans_le (by nlinarith [Int.natCast_nonneg M])
  have hpow : pole (g^M)=(M : ℤ)*pole g := by simp [pole,WithZero.log_pow]
  have hwp : pole (w₀+g^M) = pole (g^M) := by
    by_cases hw : w₀=0
    · simp [hw]
    apply congrArg WithZero.log
    rw [map_add]
    apply v.map_add_eq_of_lt_right
    apply (WithZero.log_lt_log (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hw))
      (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (pow_ne_zero _ hg)))).mp
    exact (le_max_right ..).trans_lt (hN.trans (hlarge.trans_eq hpow.symm))
  refine ⟨w₀+g^M,?_,?_,?_⟩
  · change cutoff < pole _
    rw [hwp,hpow]
    exact (le_max_left ..).trans_lt (hN.trans hlarge)
  · change ¬ (p : ℤ) ∣ pole _
    rw [hwp,hpow]
    have he : (M : ℤ)*pole g = (p : ℤ)*((N : ℤ)*pole g)+pole g := by
      dsimp [M]; ring
    rw [he]
    exact fun h => hpg ((dvd_add_right (dvd_mul_right _ _)).mp h)
  · intro i
    apply prime_at_mark_of_congr_mod_sq (q i) (hw₀ i)
    have hzg : z^p ∈ q i ^ 2 := Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (hzq i) p)
    have hgq : g ∈ q i^2 := (q i^2).mul_mem_right _ hzg
    simpa using (q i^2).pow_mem_of_mem hgq M hM

omit [IsFractionRing A K] [IsDomain A] in
/-- The actual weight can be taken congruent to one modulo the seed,
with arbitrarily large pole. It is consequently a unit at every marked
branch, including branches with ramification over the seed. -/
theorem exists_pure_weight (v : Valuation K ℤᵐ⁰) (z : A) (hz : 0 < (v (algebraMap A K z)).log)
    (cutoff : ℤ) : ∃ b : A, cutoff < (v (algebraMap A K b)).log ∧ z ∣ b-1 ∧
      ∀ (q : Ideal A) [q.IsPrime], z ∈ q → IsUnit (algebraMap A (Localization.AtPrime q) b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt cutoff
  let b := 1+z^(N+1)
  have hz' : algebraMap A K z ≠ 0 := by rintro h; simp [h] at hz
  have h : 0 < (v (algebraMap A K (z^(N+1)))).log := by
    rw [map_pow,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
    positivity
  have hv : v (algebraMap A K 1) < v (algebraMap A K (z^(N+1))) := by
    rw [map_one,map_one,← WithZero.log_lt_log one_ne_zero (v.ne_zero_iff.mpr (by
      rw [map_pow]; exact pow_ne_zero _ hz')),WithZero.log_one]
    exact h
  have hb : z ∣ b-1 := ⟨z^N,by simp [b,pow_succ',add_comm]⟩
  refine ⟨b,?_,hb,?_⟩
  · change cutoff < (v (algebraMap A K (1+z^(N+1)))).log
    rw [map_add,v.map_add_eq_of_lt_right hv,map_pow,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
    push_cast
    nlinarith [Int.natCast_nonneg N]
  · intro q hq hmem
    apply IsLocalization.map_units (Localization.AtPrime q) (⟨b,?_⟩ : q.primeCompl)
    intro hq'
    have hb' := q.mem_of_dvd hb hmem
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr (by simpa using q.sub_mem hq' hb'))

end HereditaryAtomicity.PrimeCounterexample
