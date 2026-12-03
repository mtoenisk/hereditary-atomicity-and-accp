import HereditaryAtomicity.PrimeCounterexample.MixedAffineFormula
import Mathlib.RingTheory.IntegralClosure.GoingDown
import HereditaryAtomicity.PrimeCounterexample.MixedSizeTower

/-!
# Restricting to the actual zero divisors of the protected dividend

A hypersurface in the norm support may have several sheets. Only the sheets
on which the old dividend vanishes need a ramification hypothesis in the
ordinary local argument.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedProtectedSupport

open MixedDivisorDegree MixedDivisorSupport MixedHeightOne MixedAffineDivisors MixedPrincipalSize MixedAffineFormula
open AffinePerfection CharTwoCounterexample.SmallDivisorDescent UniqueFactorizationMonoid
open scoped WithZero

noncomputable section

attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Finite ι] [Field k]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]

local notation "S" => Seed ι k

private theorem order_eq_zero_of_not_mem (P : HeightOnePoint B) (z : B) (h : z ∉ P.val.asIdeal) :
    affineOrder B P z = 0 := by
  have hz : algebraMap B (Base P) z ∉ (closedPoint P).asIdeal :=
    fun H => h ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Base P) P.val.asIdeal z).mp H)
  simp only [affineOrder, ord, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hz,
    WithZero.log_one, neg_zero]

private theorem order_nonneg (P : HeightOnePoint B) (z : B) (hz : z ≠ 0) : 0 ≤ affineOrder B P z := by
  have hz' := (map_ne_zero_iff _ (IsLocalization.injective (Base P) P.val.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hz
  have h := (WithZero.log_le_log ((closedPoint P).intValuation_ne_zero _ hz') one_ne_zero).mpr
    ((closedPoint P).intValuation_le_one (algebraMap B (Base P) z))
  simpa [affineOrder, ord] using h

/-- The degree sum involving precisely the sheets on which the dividend vanishes. -/
def protectedDegree (f z : B) : ℝ := by
  classical
  exact ∑ p : MixedAffineFormula.support (ι := ι) (k := k) B f,
    let hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
    let q := hypersurface p.val hp
    ∑ Q : Fibre q B with f ∈ (originalPoint q Q).val.asIdeal,
      weight B p.val (originalPoint q Q) * affineOrder B (originalPoint q Q) z

private theorem degree_eq_on_divisor (f z : B) {n : ℕ} (hd : z ∣ f^n) :
    protectedDegree (ι := ι) (k := k) B f z = degreeOnSupport (ι := ι) (k := k) B f z := by
  classical
  unfold protectedDegree degreeOnSupport
  apply Finset.sum_congr rfl
  intro p _
  let hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
  let q := hypersurface p.val hp
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro Q hQ hn
  have hmiss : f ∉ (originalPoint q Q).val.asIdeal := fun h => hn (Finset.mem_filter.mpr ⟨hQ,h⟩)
  have hz : z ∉ (originalPoint q Q).val.asIdeal := by
    rintro h
    exact hmiss ((originalPoint q Q).val.isPrime.mem_of_pow_mem n ((originalPoint q Q).val.asIdeal.mem_of_dvd hd h))
  change weight B p.val (originalPoint q Q) * (affineOrder B (originalPoint q Q) z : ℝ) = 0
  rw [order_eq_zero_of_not_mem B (originalPoint q Q) z hz, Int.cast_zero, mul_zero]

/-- Every original affine height-one zero appears on a seed hypersurface in
the fixed norm support, even if the fibre has several components. -/
theorem exists_fibre_of_affine_zero (f : B) (hf : f ≠ 0) (P : HeightOnePoint B)
    (hmem : f ∈ P.val.asIdeal) :
    ∃ p : MixedAffineFormula.support (ι := ι) (k := k) B f,
      let hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
      let q := hypersurface p.val hp
      ∃ Q : Fibre q B, originalPoint q Q = P := by
  classical
  let n := Algebra.intNorm S B f
  let I := P.val.asIdeal.under S
  have iPrime : I.IsPrime := P.val.isPrime.comap _
  have : FiniteDimensional (FractionRing S) (FractionRing B) :=
    Module.Finite.of_isLocalization S B (nonZeroDivisors S)
  have hn : n ≠ 0 := Algebra.intNorm_ne_zero.mpr hf
  have hN : n ∈ I := P.val.asIdeal.mem_of_dvd (Algebra.dvd_algebraMap_intNorm_self S B f) hmem
  have hPpos : I.height ≠ 0 := Ideal.height_eq_zero_iff_eq_bot.not.mpr
    (Ideal.under_ne_bot S (Ideal.ne_bot_of_height_eq_one P.property))
  have hle : I.height ≤ P.val.asIdeal.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown I P.val.asIdeal]
    exact le_self_add
  have hht : I.height = 1 := le_antisymm (hle.trans_eq P.property) (Order.one_le_iff_ne_zero.mpr hPpos)
  have hpN : (normalizedFactors n).prod ∈ I :=
    I.mem_of_dvd (prod_normalizedFactors hn).symm.dvd hN
  obtain ⟨p, hp, hpi⟩ := (iPrime.multiset_prod_mem_iff_exists_mem _).mp hpN
  let pp := prime_of_normalized_factor p hp
  let q := hypersurface p pp
  have hqI : q.val.asIdeal = I := (Ideal.eq_span_singleton_of_height_eq_one hht hpi pp).symm
  let t : q.val.asIdeal.primesOver B := ⟨P.val.asIdeal, P.val.isPrime, ⟨hqI⟩⟩
  let Q := (originalFibreEquiv (B := B) q).symm t
  refine ⟨⟨p, Multiset.mem_toFinset.mpr hp⟩, Q, ?_⟩
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact congrArg Subtype.val ((originalFibreEquiv (B := B) q).apply_symm_apply t)

variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

theorem size_eq_protectedDegree (f z : B) (hf : f ≠ 0) (hd : z ∣ f) :
    size (ι := ι) (k := k) B z = protectedDegree (ι := ι) (k := k) B f z := by
  rw [degree_eq_on_divisor B f z (n := 1) (by simpa using hd), size_eq_degreeOnSupport B f z hf hd]

theorem size_eq_protectedDegree_of_dvd_pow (f z : B) (hf : f ≠ 0) {n : ℕ}
    (hn : 0 < n) (hd : z ∣ f^n) :
    size (ι := ι) (k := k) B z = protectedDegree (ι := ι) (k := k) B f z := by
  rw [degree_eq_on_divisor B f z hd, size_eq_degreeOnSupport_of_dvd_pow B f z hf hn hd]

theorem protectedDegree_le_size (f z : B) (hz : z ≠ 0) :
    protectedDegree (ι := ι) (k := k) B f z ≤ size (ι := ι) (k := k) B z := by
  classical
  refine le_trans ?_ (degreeOnSupport_le_size (ι := ι) (k := k) B f z hz)
  unfold protectedDegree degreeOnSupport
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro Q _ _
  apply mul_nonneg
  · unfold weight
    positivity
  · exact_mod_cast order_nonneg B _ z hz

/-- The weighted sum of relative norm orders on the actual zeros of f is
the relative field degree times the upstairs size of any divisor of f. -/
theorem protectedDegree_relative_norm (C : Type*) [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    [Algebra B C] [Algebra (Seed ι k) C] [IsScalarTower (Seed ι k) B C]
    [Module.Finite B C] [FaithfulSMul B C]
    [Module.Finite (Seed ι k) C] [FaithfulSMul (Seed ι k) C]
    (f : B) (hf : f ≠ 0) (z : C) (hd : z ∣ algebraMap B C f) :
    protectedDegree (ι := ι) (k := k) B f (Algebra.intNorm B C z) =
      Module.finrank (FractionRing B) (FractionRing C) * size (ι := ι) (k := k) C z := by
  have : FiniteDimensional (FractionRing B) (FractionRing C) :=
    Module.Finite.of_isLocalization B C (nonZeroDivisors B)
  have hmap : Algebra.intNorm B C (algebraMap B C f) = f ^ Module.finrank (FractionRing B) (FractionRing C) := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [Algebra.algebraMap_intNorm_fractionRing, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing C), Algebra.norm_algebraMap, map_pow]
  have hdiv := map_dvd (Algebra.intNorm B C) hd
  rw [hmap] at hdiv
  rw [← size_eq_protectedDegree_of_dvd_pow B f _ hf Module.finrank_pos hdiv,
    MixedSizeTower.size_relative_norm (ι := ι) (k := k) B C z]

end
end HereditaryAtomicity.PrimeCounterexample.MixedProtectedSupport
