import HereditaryAtomicity.PrimeCounterexample.BalancedWild
import HereditaryAtomicity.PrimeCounterexample.BalancedWildCutoff
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidueField

/-! # The balanced branch with inseparable residue contribution

At a pole, a non-Frobenius residue can occur at the leading term of the
input itself, or at the first term left after improving an old Frobenius
approximation. One obstruction for the input works for all sufficiently
large auxiliary primes. The unique branch then has residue degree `p`.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain

/-- In the residue branch, the residue of the actual scaled corrected
coordinate generates the entire purely inseparable residue field of degree
`p` over the old residue field. -/
theorem residue_generator_of_balanced_split {A B K E : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B] [Field K] [Field E] [Algebra K E]
    [Algebra A K] [IsFractionRing A K] [Algebra A E] [IsScalarTower A K E]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (p : ℕ) [Fact p.Prime] [CharP E p]
    {b c : E} {f a s : K} {L m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hsum : m+n = p*L)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hu : v.valuation K (s^p * (f^n - a^p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hu.le)
    (hdeg : w.asIdeal.inertiaDeg A = p) :
    letI := (Ideal.ResidueField.map v.asIdeal w.asIdeal (algebraMap A B)
      (w.asIdeal.over_def v.asIdeal)).toAlgebra
    ∃ hy : w.valuation E (algebraMap K E s * (-(b^L) - algebraMap K E a)) ≤ 1,
      IntermediateField.adjoin v.asIdeal.ResidueField {boundaryResidue w hy} = ⊤ ∧
      IsPurelyInseparable v.asIdeal.ResidueField w.asIdeal.ResidueField := by
  let : CharP K p := (algebraMap K E).charP (algebraMap K E).injective p
  let : CharP A p := (algebraMap A K).charP (IsFractionRing.injective A K) p
  exact isPurelyInseparable_residue_of_valuation_close v w hdeg hu hres
    (balanced_corrected_coordinate_close v w p hm hn hsum hprod hrel hf hdom hu)

/-- If the normalized initial term or the normalized first Frobenius remainder
of the old input has non-Frobenius residue, the balanced cover of degree
`p*L` is a field, with a unique prolongation of index `L` and residue degree
`p` for every sufficiently large prime `L`. The witness for the old
obstruction is fixed before `L` is chosen. The residue extension at this
same prime is purely inseparable. -/
theorem eventually_branch_of_seed_residue_with_purity {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A)
    {f a s : K} (hf : 1 < v.valuation K f)
    (hcase : a = 0 ∨ v.valuation K (f - a ^ p) < v.valuation K f)
    (hs : v.valuation K (s ^ p * (f - a ^ p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x ^ p ≠ boundaryResidue v hs.le) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
        Nonempty (FactorCover.Ring f (p*L-n) n ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ (w : HeightOneSpectrum (integralClosure A E)) (hwo : w.asIdeal.LiesOver v.asIdeal),
           w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p ∧
           (∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) ∧
           (letI := (Ideal.ResidueField.map v.asIdeal w.asIdeal
              (algebraMap A (integralClosure A E)) hwo.over).toAlgebra
            IsPurelyInseparable v.asIdeal.ResidueField w.asIdeal.ResidueField)) := by
  let V := v.valuation K
  have hneq : f ≠ a ^ p := by intro h; simp [h] at hs
  have hcut : ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      V f ^ (n*n) < V (f^n - (a^n)^p) ^ (p*L) := by
    rcases hcase with rfl | hclose
    · refine ⟨7, ?_⟩
      intro L hL hprime
      let n := smallExponent p L
      obtain ⟨_, hh, ht, _⟩ := smallExponent_spec hp.out hprime (by omega : 6 < L)
      change 2 * n < p * L at hh
      change p * L < 3 * n at ht
      have hn : 0 < n := by omega
      change V f ^ (n*n) < V (f^n - ((0:K)^n)^p) ^ (p*L)
      simp only [zero_pow hn.ne', zero_pow hp.out.ne_zero, sub_zero, map_pow, ← pow_mul]
      exact pow_lt_pow_right₀ hf (Nat.mul_lt_mul_of_pos_left (by omega) hn)
    · exact eventually_power_difference_dominates p V hf hneq hclose
  obtain ⟨N, hN⟩ := hcut
  let H := (WithZero.log (V f)).natAbs
  refine ⟨max (max N 7) (max (p+1) (H+1)), ?_⟩
  intro L hL hprime
  have h7 : 6 < L := by omega
  have hpL : p < L := by omega
  have hHL : H < L := by omega
  let n := smallExponent p L
  obtain ⟨hcop, hh, ht, _⟩ := smallExponent_spec hp.out hprime h7
  change (p * L).Coprime n at hcop
  change 2 * n < p * L at hh
  change p * L < 3 * n at ht
  have hn : 0 < n := by omega
  have hn' : ¬ p ∣ n := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcop).1
  have hsum : p*L - n + n = p*L := by omega
  have hm' : ¬ p ∣ p*L - n := by
    intro h
    exact hn' ((Nat.dvd_add_right h).mp (by rw [hsum]; exact dvd_mul_right p L))
  have hlog : 0 < (V f).log := (WithZero.lt_log_iff_exp_lt (zero_lt_one.trans hf).ne').mpr (by simpa using hf)
  have hH : 0 < H := Int.natAbs_pos.mpr hlog.ne'
  have hLc : L.Coprime (n*H) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_mul_iff_left.mp hcop).2,
      hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hH hHL)⟩
  have hLp : L.Coprime p := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.out.pos hpL)
  have hdom := hN L (by omega) hprime
  have hnorm : ∃ t : K, ∃ ht : V (t^p * (f^n - (a^n)^p)) = 1,
      ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v ht.le := by
    rcases hcase with rfl | hclose
    · have hs' : v.valuation K (s^p*f) = 1 := by simpa only [zero_pow hp.out.ne_zero, sub_zero] using hs
      have hr' : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hs'.le := by
        simpa only [zero_pow hp.out.ne_zero, sub_zero] using hres
      simpa only [zero_pow hn.ne', zero_pow hp.out.ne_zero, sub_zero] using
        wild_power_residue_at_leading_term v p hn' hs' hr'
    · obtain ⟨t, ht, _, hr⟩ := wild_power_residue_of_approximation v p hn' hclose hs hres
      exact ⟨t, ht, hr⟩
  obtain ⟨t, hu, hr⟩ := hnorm
  let m := p*L-n
  have hm : 0 < m := by dsimp [m]; omega
  have hdom' : v.valuation K f ^ (n*n) < v.valuation K (f^n - (a^n)^p) ^ (m+n) := by
    change v.valuation K f ^ (n*n) < v.valuation K (f^n - (a^n)^p) ^ (p*L-n+n)
    rw [hsum]
    exact hdom
  obtain ⟨E, hsep, hdeg, ⟨φ⟩, hbranch⟩ :=
    exists_branch_of_residue_obstruction (Ω := Ω) p v hm hn hm' hsum hprime.pos hLp hf hLc hdom' hu hr
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdeg ▸ Nat.mul_pos hp.out.pos hprime.pos)
  let : Algebra.IsSeparable K E := hsep
  let : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FaithfulSMul A E := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  let B := integralClosure A E
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  obtain ⟨hDed, hfinite, _, hFrac, _⟩ := FactorCover.integralClosure_finiteFlat_degree A K E
  let : IsDedekindDomain B := hDed
  let : Module.Finite A B := hfinite
  let : IsFractionRing B E := hFrac
  obtain ⟨w, hwo, he, hresdeg, huniq⟩ := hbranch
  let : w.asIdeal.LiesOver v.asIdeal := hwo
  let b := φ (FactorCover.B f m n)
  let c := φ (FactorCover.C f m n)
  have hbc : b*c = algebraMap K E f := by
    simpa only [b, c, map_mul, AlgEquiv.commutes] using congrArg φ (FactorCover.mul_coordinates f m n)
  have hrel : b^m + c^n = 1 := by
    simpa only [b, c, map_pow, map_add, map_one] using congrArg φ (FactorCover.add_powers f m n)
  obtain ⟨_, _, hpure⟩ :=
    residue_generator_of_balanced_split (B := B) v w p hm hn hsum hbc hrel hf hdom' hu hr hresdeg
  exact ⟨E, hsep, hdeg, ⟨φ⟩, w, hwo, he, hresdeg, huniq, hpure⟩

/-- If the normalized initial term or the normalized first Frobenius remainder
of the old input has non-Frobenius residue, the balanced cover of degree
`p*L` is a field, with a unique prolongation of index `L` and residue degree
`p` for every sufficiently large prime `L`. The witness for the old
obstruction is fixed before `L` is chosen. -/
theorem eventually_branch_of_seed_residue {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A)
    {f a s : K} (hf : 1 < v.valuation K f)
    (hcase : a = 0 ∨ v.valuation K (f - a ^ p) < v.valuation K f)
    (hs : v.valuation K (s ^ p * (f - a ^ p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x ^ p ≠ boundaryResidue v hs.le) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
        Nonempty (FactorCover.Ring f (p*L-n) n ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
           w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p ∧
           ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  obtain ⟨N, hN⟩ := eventually_branch_of_seed_residue_with_purity (Ω := Ω) p v hf hcase hs hres
  refine ⟨N, fun L hL hpL => ?_⟩
  obtain ⟨E, hsep, hdeg, hequiv, w, hwo, he, hresdeg, huniq, _⟩ := hN L hL hpL
  exact ⟨E, hsep, hdeg, hequiv, w, hwo, he, hresdeg, huniq⟩

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
