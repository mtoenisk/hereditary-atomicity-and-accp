import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Localization of Frobenius closure

Membership of a numerator in the localized base can be tested by a single
denominator, even when the maps to the localizations have kernels. The same
calculation localizes closure under taking roots and glues elementwise
Frobenius return over maximal ideals.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

section Localization

variable (M : Submonoid R)
variable (Rₘ Bₘ : Type*) [CommRing Rₘ] [CommRing Bₘ]
  [Algebra R Rₘ] [IsLocalization M Rₘ]
  [Algebra B Bₘ] [IsLocalization (Algebra.algebraMapSubmonoid B M) Bₘ]
  [Algebra R Bₘ] [IsScalarTower R B Bₘ] [Algebra Rₘ Bₘ] [IsScalarTower R Rₘ Bₘ]

/-- Membership in the image of the localized base is equivalent to clearing
one denominator in the original rings. -/
theorem localized_mem_range_iff (b : B) :
    algebraMap B Bₘ b ∈ Set.range (algebraMap Rₘ Bₘ) ↔
      ∃ s : M, algebraMap R B s * b ∈ Set.range (algebraMap R B) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨a,s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    rw [IsLocalization.algebraMap_mk' B Rₘ Bₘ, IsLocalization.mk'_eq_iff_eq_mul,
      ← map_mul, IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid B M)] at hx
    obtain ⟨⟨_, t, ht, rfl⟩, h⟩ := hx
    refine ⟨⟨t, ht⟩ * s, t * a, ?_⟩
    simpa only [Submonoid.coe_mul, map_mul, mul_assoc, mul_comm b] using h
  · rintro ⟨s, a, ha⟩
    refine ⟨IsLocalization.mk' Rₘ a s, ?_⟩
    rw [IsLocalization.algebraMap_mk' B Rₘ Bₘ, IsLocalization.mk'_eq_iff_eq_mul,
      ← map_mul]
    exact congrArg (algebraMap B Bₘ) (ha.trans (mul_comm _ _))

include M in
/-- Relative closure under a positive power survives localization. In
particular this applies to every iterate of the Frobenius. -/
theorem power_root_closed_localization (q : ℕ) (hq : 0 < q)
    (hroot : ∀ b : B, b ^ q ∈ Set.range (algebraMap R B) → b ∈ Set.range (algebraMap R B))
    (z : Bₘ) (hz : z ^ q ∈ Set.range (algebraMap Rₘ Bₘ)) :
    z ∈ Set.range (algebraMap Rₘ Bₘ) := by
  obtain ⟨⟨b, _, s, hs, rfl⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B M) z
  let s' : M := ⟨s, hs⟩
  let d : Algebra.algebraMapSubmonoid B M := ⟨algebraMap R B s, Algebra.mem_algebraMapSubmonoid_of_mem s'⟩
  obtain ⟨a, ha⟩ := hz
  have hnum : algebraMap B Bₘ (b ^ q) ∈ Set.range (algebraMap Rₘ Bₘ) := by
    refine ⟨a * (algebraMap R Rₘ s) ^ q, ?_⟩
    rw [map_mul, map_pow, ha, ← IsScalarTower.algebraMap_apply R Rₘ Bₘ,
      IsScalarTower.algebraMap_apply R B Bₘ, ← mul_pow, map_pow]
    exact congrArg (fun y : Bₘ => y ^ q) (IsLocalization.mk'_spec Bₘ b d)
  obtain ⟨t, c, hc⟩ := (localized_mem_range_iff M Rₘ Bₘ (b ^ q)).mp hnum
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have htb : algebraMap R B t * b ∈ Set.range (algebraMap R B) := by
    apply hroot
    refine ⟨(t : R) ^ q' * c, ?_⟩
    rw [map_mul, map_pow, hc, mul_pow, pow_succ (algebraMap R B t), mul_assoc]
  obtain ⟨v, hv⟩ := (localized_mem_range_iff M Rₘ Bₘ b).mpr ⟨t, htb⟩
  refine ⟨v * IsLocalization.mk' Rₘ 1 s', ?_⟩
  rw [map_mul, hv, IsLocalization.algebraMap_mk' B Rₘ Bₘ, map_one]
  exact (IsLocalization.mk'_eq_mul_mk'_one b d).symm

end Localization

/-- Base membership can be checked at all maximal ideals. -/
theorem mem_range_of_localized_maximal (b : B)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      algebraMap B (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) b ∈
        Set.range (algebraMap (Localization P.primeCompl)
          (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)))) :
    b ∈ Set.range (algebraMap R B) := by
  let N := (Algebra.linearMap R B).range
  let I : Ideal R := N.comap (LinearMap.toSpanSingleton R B b)
  suffices htop : I = ⊤ by simpa [I, N] using I.eq_top_iff_one.mp htop
  by_contra hne
  obtain ⟨P, hP, hIP⟩ := I.exists_le_maximal hne
  let : P.IsMaximal := hP
  obtain ⟨s, hs⟩ := (localized_mem_range_iff P.primeCompl _ _ b).mp (h P)
  exact s.property (hIP (by simpa [I, N, Algebra.smul_def] using hs))

/-- Exponents in the maximal-local hypotheses may vary with the maximal
ideal. The global exponent may depend on the chosen element. -/
theorem exists_pow_mem_range_of_localized_maximal
    (p : ℕ) [Fact p.Prime] [CharP B p] (b : B)
    (h : ∀ (P : Ideal R) [P.IsMaximal], ∃ n : ℕ,
      (algebraMap B (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) b) ^ p ^ n ∈
        Set.range (algebraMap (Localization P.primeCompl)
          (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)))) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  let C := Subalgebra.perfectClosure R B p
  let I : Ideal R := C.toSubmodule.comap (LinearMap.toSpanSingleton R B b)
  suffices htop : I = ⊤ by
    change b ∈ C
    simpa [I] using I.eq_top_iff_one.mp htop
  by_contra hne
  obtain ⟨P, hP, hIP⟩ := I.exists_le_maximal hne
  let : P.IsMaximal := hP
  obtain ⟨n, hn⟩ := h P
  rw [← map_pow] at hn
  obtain ⟨s, a, ha⟩ := (localized_mem_range_iff P.primeCompl _ _ (b ^ p ^ n)).mp hn
  apply s.property
  apply hIP
  change (s : R) • b ∈ C
  rw [Algebra.smul_def]
  refine ⟨n, (s : R) ^ (p ^ n - 1) * a, ?_⟩
  rw [map_mul, map_pow, ha, mul_pow, ← mul_assoc, ← pow_succ]
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))]

/-- Finite generation allows a single denominator for an entire algebra.
The allowed denominators can be any multiplicative submonoid of the base. -/
theorem exists_common_denominator_of_finite [Module.Finite R B] (M : Submonoid R)
    (h : ∀ b : B, ∃ s : M, algebraMap R B s * b ∈ Set.range (algebraMap R B)) :
    ∃ s : M, ∀ b : B, algebraMap R B s * b ∈ Set.range (algebraMap R B) := by
  let N := (Algebra.linearMap R B).range
  have clear (L : Submodule R B) (hL : L.FG) :
      ∃ s : M, ∀ x ∈ L, (s : R) • x ∈ N := by
    induction L, hL using Submodule.fg_induction with
    | singleton x =>
      obtain ⟨s, hs⟩ := h x
      refine ⟨s, fun y hy => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_comm]
      exact N.smul_mem r (by simpa [N, Algebra.smul_def] using hs)
    | sup L K _ _ hL hK =>
      obtain ⟨s, hs⟩ := hL
      obtain ⟨t, ht⟩ := hK
      refine ⟨s * t, fun x hx => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (s : R) (t : R) y]
      exact N.add_mem (N.smul_mem _ (hs _ hy)) (N.smul_mem _ (ht _ hz))
  obtain ⟨s, hs⟩ := clear ⊤ (Module.finite_def.mp inferInstance)
  exact ⟨s, fun b => by simpa [N, Algebra.smul_def] using hs b Submodule.mem_top⟩

/-- Applied off a prime of the target, the common denominator gives a
conductor element outside that prime. -/
theorem exists_conductor_outside_prime_of_finite [Module.Finite R B] (Q : Ideal B) [Q.IsPrime]
    (h : ∀ b : B, ∃ s : R, algebraMap R B s ∉ Q ∧
      algebraMap R B s * b ∈ Set.range (algebraMap R B)) :
    ∃ s : R, algebraMap R B s ∉ Q ∧ ∀ b : B, algebraMap R B s * b ∈ Set.range (algebraMap R B) := by
  let M := (Q.comap (algebraMap R B)).primeCompl
  obtain ⟨s, hs⟩ := exists_common_denominator_of_finite M (fun b => by
    obtain ⟨t, ht, hb⟩ := h b
    exact ⟨⟨t, ht⟩, hb⟩)
  exact ⟨s, s.property, hs⟩

end HereditaryAtomicity.PrimeCounterexample
