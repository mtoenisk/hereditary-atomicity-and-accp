import HereditaryAtomicity.AffinePerfection.FrobeniusFinite
import Mathlib.Data.Int.LeastGreatest
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Filtration

/-!
# Frobenius approximations in a geometric DVR

Over the image of Frobenius the valuation ring is a finite module. Krull
intersection in the module modulo the scalars bounds the precision attained
by approximating a non-Frobenius element by powers. This also works for fractions,
after scaling the input and all its approximants by the same power.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open scoped WithZero

/-- A subring finite in its ambient ring is closed under approximations
to all powers of any nonunit of the Noetherian local subring. -/
theorem mem_subring_of_all_scalar_approximations {A : Type*} [CommRing A]
    (S : Subring A) [IsLocalRing S] [IsNoetherianRing S] [Module.Finite S A]
    (t : S) (ht : ¬ IsUnit t) (x : A)
    (hap : ∀ n : ℕ, ∃ (a : S) (b : A), x = (a : A) + (t ^ n) • b) :
    x ∈ S := by
  let P := (Algebra.linearMap S A).range
  let I := Ideal.span ({t} : Set S)
  have hzero (a : S) : P.mkQ (a : A) = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr ⟨a, rfl⟩
  have hall : P.mkQ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule S (A ⧸ P)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨a, b, h⟩ := hap n
    rw [h, map_add, hzero, zero_add, map_smul]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) Submodule.mem_top
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.span_singleton_ne_top ht)] at hall
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero P).mp ((Submodule.mem_bot S).mp hall)
  exact (show (a : A) = x from ha) ▸ a.property

/-- A uniform finite cut for all integral approximants. No completeness
or residue-field hypothesis is required. -/
theorem exists_integral_frobenius_cutoff {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    [Module.Finite (frobenius A p).range A]
    (π x : A) (hπ : ¬ IsUnit π) (hx : ∀ a : A, a ^ p ≠ x) :
    ∃ N : ℕ, ∀ a : A, ¬ π ^ (p * N) ∣ x - a ^ p := by
  classical
  let S := (frobenius A p).range
  let : IsLocalRing S := IsLocalRing.of_surjective' (frobenius A p).rangeRestrict
    (frobenius A p).rangeRestrict_surjective
  let t : S := (frobenius A p).rangeRestrict π
  have ht : ¬ IsUnit t := fun hu =>
    hπ ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (hu.map S.subtype))
  by_contra! h
  have hmem := mem_subring_of_all_scalar_approximations S t ht x (fun n => by
    obtain ⟨a, b, hb⟩ := h n
    refine ⟨(frobenius A p).rangeRestrict a, b, ?_⟩
    change x = a ^ p + (π ^ p) ^ n * b
    rw [← pow_mul]
    exact sub_eq_iff_eq_add'.mp hb)
  obtain ⟨a, ha⟩ := hmem
  exact hx a ha

/-- A non-Frobenius fraction has a positive lower bound for the valuations
of *all* its approximation errors. The threshold is a power of the chosen
nonunit, so a uniformizer gives an integer cut on the possible orders. -/
theorem exists_fraction_frobenius_cutoff {A K Γ : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (hv : v.Integers A)
    (p : ℕ) [Fact p.Prime] [CharP A p] [Module.Finite (frobenius A p).range A]
    (π : A) (hπ : ¬ IsUnit π) (f : K) (hf : ∀ a : K, a ^ p ≠ f) :
    ∃ N : ℕ, ∀ a : K, v (algebraMap A K π) ^ (p*N) < v (f - a ^ p) := by
  let F := algebraMap A K
  obtain ⟨r, s, hs, hfrac⟩ := IsFractionRing.div_surjective A f
  have hs0 : F s ≠ 0 :=
    (map_ne_zero_iff F hv.hom_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let x := r * s ^ (p-1)
  have hsPow : F s ^ p = F s ^ (p-1) * F s := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hscale : F x = F s ^ p * f := by
    change F (r * s ^ (p-1)) = F s ^ p * f
    rw [map_mul, map_pow, ← hfrac]
    change F r * F s ^ (p-1) = F s ^ p * (F r / F s)
    rw [hsPow]
    field_simp
  have hx (a : A) : a ^ p ≠ x := by
    intro h
    apply hf (F a / F s)
    rw [div_pow, ← map_pow, h, hscale, mul_div_cancel_left₀ _ (pow_ne_zero _ hs0)]
  obtain ⟨N, hN⟩ := exists_integral_frobenius_cutoff p π x hπ hx
  refine ⟨N, fun a => ?_⟩
  by_contra! hsmall
  have hdiff : F x - (F s*a)^p = (F s)^p * (f-a^p) := by rw [hscale, mul_pow]; ring
  have hscaled : v (F x - (F s*a)^p) ≤ v (F π)^(p*N) := by
    rw [hdiff, map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hv.map_le_one s))).trans hsmall
  have hint : v (F s*a) ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le hp.ne').mp
    rw [← map_pow, ← sub_sub_cancel (F x) ((F s*a)^p)]
    exact v.map_sub_le (hv.map_le_one x)
      (hscaled.trans (pow_le_one₀ zero_le (hv.map_le_one π)))
  obtain ⟨b, hb⟩ := hv.exists_of_le_one hint
  apply hN b
  apply hv.dvd_of_le
  simpa only [map_sub, map_pow, hb] using hscaled

/-- The valuation rings at divisors of varieties over perfect constants
are essentially of finite type, providing the finite-module input. -/
theorem exists_geometric_frobenius_cutoff {A K Γ : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Field K]
    [Algebra k A] [Algebra.EssFiniteType k A] [Algebra A K] [IsFractionRing A K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (hv : v.Integers A)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP A p] [PerfectRing k p]
    (π : A) (hπ : ¬ IsUnit π) (f : K) (hf : ∀ a : K, a ^ p ≠ f) :
    ∃ N : ℕ, ∀ a : K, v (algebraMap A K π) ^ (p*N) < v (f-a^p) := by
  let := AffinePerfection.finite_over_frobenius_range k A p
  exact exists_fraction_frobenius_cutoff v hv p π hπ f hf

/-- A discrete geometric valuation admits a best Frobenius approximation
in its original fraction field. A nonzero nonunit of the stage suffices
to bound the possible integral logarithms from below. -/
theorem exists_geometric_best_frobenius {A K : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Field K]
    [Algebra k A] [Algebra.EssFiniteType k A] [Algebra A K] [IsFractionRing A K]
    (v : Valuation K ℤᵐ⁰) (hv : v.Integers A)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP A p] [PerfectRing k p]
    (π : A) (hπ0 : π ≠ 0) (hπ : ¬ IsUnit π) (f : K) (hf : ∀ a : K, a ^ p ≠ f) :
    ∃ a : K, ∀ b : K, v (f-a^p) ≤ v (f-b^p) := by
  obtain ⟨N, h⟩ := exists_geometric_frobenius_cutoff k v hv p π hπ f hf
  have hpos := pow_ne_zero (p*N) (v.ne_zero_iff.mpr
    ((map_ne_zero_iff (algebraMap A K) hv.hom_inj).mpr hπ0))
  have hnonzero (a : K) : v (f-a^p) ≠ 0 := v.ne_zero_iff.mpr (sub_ne_zero.mpr (hf a).symm)
  let P (z : ℤ) := ∃ a : K, WithZero.log (v (f-a^p)) = z
  have hbound : ∃ t, ∀ z, P z → t ≤ z := by
    refine ⟨WithZero.log (v (algebraMap A K π) ^ (p*N)), ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (WithZero.log_le_log hpos (hnonzero a)).mpr (h a).le
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Int.exists_least_of_bdd hbound ⟨_, 0, rfl⟩
  exact ⟨a, fun b => (WithZero.log_le_log (hnonzero a) (hnonzero b)).mp (ha _ ⟨b, rfl⟩)⟩

/-- At a height-one prime of a geometric Dedekind domain the approximation
is attained in the original function field. The localized ring and its
chosen uniformizer are internal to the proof. -/
theorem exists_best_frobenius_at_heightOne {A K : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra A K] [IsFractionRing A K] (v : IsDedekindDomain.HeightOneSpectrum A)
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (f : K) (hf : ∀ a : K, a ^ p ≠ f) :
    ∃ a : K, ∀ b : K, v.valuation K (f-a^p) ≤ v.valuation K (f-b^p) := by
  let V := v.valuationSubringAtPrime K
  let : Algebra k V := ((algebraMap A V).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k A V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.EssFiniteType A V := .of_isLocalization _ v.asIdeal.primeCompl
  let : Algebra.EssFiniteType k V := .comp _ A _
  let : CharP V p := charP_of_injective_algebraMap (algebraMap k V).injective p
  have hv : (v.valuation K).Integers V := by
    change (v.valuation K).Integers (v.valuationSubringAtPrime K)
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    exact Valuation.valuationSubring.integers _
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hlt : v.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  obtain ⟨u, hu⟩ := hv.exists_of_le_one hlt.le
  have hu0 : u ≠ 0 := fun h =>
    WithZero.exp_ne_zero (a := (-1 : ℤ)) (by simpa [← hu, h] using hπ.symm)
  have hnu : ¬ IsUnit u := fun h => hlt.ne (hu ▸ hv.one_of_isUnit h)
  exact exists_geometric_best_frobenius k _ hv p u hu0 hnu f hf

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
