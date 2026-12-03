import HereditaryAtomicity.DVRBase.ArithmeticComponentDescent
import HereditaryAtomicity.ComaximalFactorization
import HereditaryAtomicity.PicardRootTransport
import Mathlib.FieldTheory.Perfect

/-!
# Roots of actual invertible fractional ideals

Components on one fixed clopen support turn roots in the fraction field into
roots of invertible ideals. No normality or perfectness of the source is used.
-/

noncomputable section
namespace HereditaryAtomicity

open scoped nonZeroDivisors
open DVRBase

variable {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]

/-- Every comaximal factor is the component selected by a clopen of its
principal fibre. -/
theorem exists_componentIdeal_eq_of_isComaximalFactor {a : R} (ha : a ≠ 0)
    {I : Ideal R} (hI : IsComaximalFactor a I) :
    ∃ (U : Set (MaximalSpectrum R)) (hU : IsClopenInFiber a U),
      componentIdeal hU a ha = I := by
  obtain ⟨e, c, hIe, he⟩ := hI.exists_liftedComponent
  let U : Set (MaximalSpectrum R) := {P | a ∈ P.asIdeal} ∩ {P | e ∈ P.asIdeal}
  have hU : IsClopenInFiber a U := (IsClopenInFiber.fiber a).inter_support ha e
  refine ⟨U, hU, ?_⟩
  rw [hIe]
  apply Ideal.eq_of_localization_maximal
  intro P hP
  let Q : MaximalSpectrum R := ⟨P, hP⟩
  have hidem : e * (1 - e) ∈ Ideal.span {a} :=
    Ideal.mem_span_singleton.mpr ⟨c, he⟩
  by_cases heP : e ∈ P
  · by_cases haP : a ∈ P
    · rw [(componentIdeal_spec hU a ha).map_mem Q ⟨haP, heP⟩,
        liftedComponent_map_of_mem P a e hidem heP]
    · rw [(componentIdeal_spec hU a ha).map_not_mem Q (fun h => haP h.1),
        liftedComponent_map_of_mem P a e hidem heP]
      exact (Ideal.span_singleton_eq_top.mpr
        ((IsLocalization.AtPrime.isUnit_to_map_iff _ P a).mpr haP)).symm
  · rw [(componentIdeal_spec hU a ha).map_not_mem Q (fun h => heP h.2),
      liftedComponent_map_of_not_mem P a e heP]

/-- A root of a source element in its fraction field gives a root of its
actual component ideal on any fixed clopen support. -/
theorem exists_componentUnit_root {a : R} {U : Set (MaximalSpectrum R)}
    (hU : IsClopenInFiber a U) (d : R) (hd : d ≠ 0) (n : ℕ) (hn : 0 < n)
    [PerfectRing (FractionRing R) n] :
    ∃ H : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      H ^ n = componentUnit hU d hd := by
  let K := FractionRing R
  obtain ⟨γ, hγ⟩ := (PerfectRing.bijective_frobenius (R := K) (p := n)).2
    (algebraMap R K d)
  change γ ^ n = algebraMap R K d at hγ
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective (A := R) γ
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcK : algebraMap R K c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hpow : b ^ n = d * c ^ n := by
    apply IsFractionRing.injective R K
    simp only [map_pow, map_mul]
    rw [← hγ, ← hbc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hcK)]
  have hb0 : b ≠ 0 := by
    intro hb
    have hz := hpow
    rw [hb, zero_pow (Nat.ne_of_gt hn)] at hz
    exact (mul_ne_zero hd (pow_ne_zero n hc0)) hz.symm
  have heq : componentUnit hU b hb0 ^ n =
      componentUnit hU d hd * componentUnit hU c hc0 ^ n := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, componentUnit_coe,
      ← FractionalIdeal.coeIdeal_pow, ← FractionalIdeal.coeIdeal_mul]
    rw [← componentIdeal_pow, ← componentIdeal_pow, ← componentIdeal_mul]
    simp only [hpow]
  refine ⟨componentUnit hU b hb0 / componentUnit hU c hc0, ?_⟩
  rw [div_pow, heq, mul_div_cancel_right]

/-- Every actual comaximal factor has an actual fractional ideal root when
the fraction field admits roots. -/
theorem exists_fractionalIdeal_root_of_isComaximalFactor {a : R} (ha : a ≠ 0)
    {I : Ideal R} (hI : IsComaximalFactor a I) (n : ℕ) (hn : 0 < n)
    [PerfectRing (FractionRing R) n] :
    ∃ H : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (H : FractionalIdeal R⁰ (FractionRing R)) ^ n = I := by
  obtain ⟨U, hU, hUI⟩ := exists_componentIdeal_eq_of_isComaximalFactor ha hI
  obtain ⟨H, hH⟩ := exists_componentUnit_root hU a ha n hn
  refine ⟨H, ?_⟩
  have he := congrArg (fun J : (FractionalIdeal R⁰ (FractionRing R))ˣ =>
    (J : FractionalIdeal R⁰ (FractionRing R))) hH
  simpa only [Units.val_pow_eq_pow_val, componentUnit_coe, hUI] using he

/-- Every invertible integral ideal has an invertible fractional ideal root.
Comaximal factorization is constructed from the original ideal. -/
theorem exists_invertibleIdeal_root (I : Ideal R)
    (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (n : ℕ) (hn : 0 < n) [PerfectRing (FractionRing R) n] :
    ∃ H : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (H : FractionalIdeal R⁰ (FractionRing R)) ^ n = I := by
  obtain ⟨a, ha, hIa⟩ := exists_isComaximalFactor_of_invertible I hI
  exact exists_fractionalIdeal_root_of_isComaximalFactor ha hIa n hn

/-- Root existence for every actual invertible fractional ideal. -/
theorem fractionalIdealUnit_pow_surjective_of_perfectFractionRing
    (n : ℕ) (hn : 0 < n) [PerfectRing (FractionRing R) n] :
    Function.Surjective (fun H : (FractionalIdeal R⁰ (FractionRing R))ˣ => H ^ n) :=
  fractionalIdealUnit_pow_surjective_of_integral_roots n
    (fun I hI => exists_invertibleIdeal_root I hI n hn)

/-- Compatible roots of any invertible fractional ideal, including all
iterated-power identities. -/
theorem exists_fractionalIdealUnit_root_tower_of_perfectFractionRing
    (n : ℕ) (hn : 0 < n) [PerfectRing (FractionRing R) n]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ∃ H : ℕ → (FractionalIdeal R⁰ (FractionRing R))ˣ,
      H 0 = I ∧ (∀ k, H (k + 1) ^ n = H k) ∧ ∀ k, H k ^ (n ^ k) = I :=
  exists_fractionalIdealUnit_root_tower_of_integral_roots n
    (fun J hJ => exists_invertibleIdeal_root J hJ n hn) I

/-- Frobenius roots as fractional ideals: each term is invertible,
starts at the given ideal, and is a compatible root of the preceding term. -/
theorem exists_fractionalIdeal_root_tower_of_perfectFractionRing
    (n : ℕ) (hn : 0 < n) [PerfectRing (FractionRing R) n]
    (I : FractionalIdeal R⁰ (FractionRing R)) (hI : IsUnit I) :
    ∃ H : ℕ → FractionalIdeal R⁰ (FractionRing R),
      H 0 = I ∧ (∀ k, IsUnit (H k)) ∧ (∀ k, H (k + 1) ^ n = H k) ∧
        ∀ k, H k ^ (n ^ k) = I := by
  obtain ⟨H, h0, hs, hp⟩ :=
    exists_fractionalIdealUnit_root_tower_of_perfectFractionRing n hn hI.unit
  refine ⟨fun k => (H k : FractionalIdeal R⁰ (FractionRing R)), ?_,
    fun k => (H k).isUnit, ?_, ?_⟩
  · change (H 0 : FractionalIdeal R⁰ (FractionRing R)) = I
    rw [h0, IsUnit.unit_spec]
  · intro k
    exact congrArg (fun J : (FractionalIdeal R⁰ (FractionRing R))ˣ =>
      (J : FractionalIdeal R⁰ (FractionRing R))) (hs k)
  · intro k
    have he := congrArg (fun J : (FractionalIdeal R⁰ (FractionRing R))ˣ =>
      (J : FractionalIdeal R⁰ (FractionRing R))) (hp k)
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using he

/-- The actual ideal class group is divisible by every positive exponent
for which the fraction field is perfect. In characteristic p this is the
p-divisibility of the sequence of Frobenius roots. -/
theorem classGroup_pow_surjective_of_perfectFractionRing
    (n : ℕ) (hn : 0 < n) [PerfectRing (FractionRing R) n] :
    Function.Surjective (fun c : ClassGroup R => c ^ n) :=
  classGroup_pow_surjective_of_integral_roots n
    (fun I hI => exists_invertibleIdeal_root I hI n hn)

end HereditaryAtomicity
