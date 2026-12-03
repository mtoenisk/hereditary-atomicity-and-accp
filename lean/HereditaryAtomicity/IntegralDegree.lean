import HereditaryAtomicity.FiniteNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Bounds on integral degree

A degree bound is a uniform bound on actual monic equations for individual
algebra elements. It is unrelated to a module rank or a fraction-field degree.
-/

namespace HereditaryAtomicity

open Polynomial

/-- Every element has a monic equation of degree at most the specified bound. -/
def IntegralDegreeLE (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (d : ℕ) : Prop :=
  ∀ x : S, ∃ p : Polynomial R, p.Monic ∧ p.natDegree ≤ d ∧ aeval x p = 0

/-- A positive uniform bound on degrees of monic integral equations. -/
def HasBoundedIntegralDegree (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ d : ℕ, 0 < d ∧ IntegralDegreeLE R S d

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem IntegralDegreeLE.mono {d e : ℕ} (h : IntegralDegreeLE R S d) (hde : d ≤ e) :
    IntegralDegreeLE R S e := by
  intro x
  obtain ⟨p, hp, hd, hx⟩ := h x
  exact ⟨p, hp, hd.trans hde, hx⟩

theorem IntegralDegreeLE.isIntegral {d : ℕ} (h : IntegralDegreeLE R S d) (x : S) :
    IsIntegral R x := by
  obtain ⟨p, hp, _, hx⟩ := h x
  exact ⟨p, hp, hx⟩

/-- Clearing an integral equation returns a power of its numerator to a
principal ideal in the original source ring. -/
theorem dvd_pow_natDegree_of_monic_aeval_div_eq_zero
    [IsDomain R] {K : Type*} [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    (p : Polynomial R) (hp : p.Monic) (x y : R) (hy : y ≠ 0)
    (hroot : aeval (algebraMap R K x / algebraMap R K y) p = 0) :
    y ∣ x ^ p.natDegree := by
  classical
  let q := p.scaleRoots y
  have hrootq : aeval (algebraMap R K x) q = 0 :=
    scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero hinj hroot
      (mem_nonZeroDivisors_iff_ne_zero.mpr hy)
  have heval : q.eval x = 0 := by
    apply hinj
    simpa only [map_zero, aeval_algebraMap_apply_eq_algebraMap_eval] using hrootq
  have heq : (∑ i ∈ Finset.range p.natDegree, q.coeff i * x ^ i) + x ^ p.natDegree = 0 := by
    simpa only [eval_eq_sum_range, Finset.sum_range_succ, q,
      natDegree_scaleRoots, coeff_scaleRoots_natDegree, hp.leadingCoeff, one_mul] using heval
  have hsum : y ∣ ∑ i ∈ Finset.range p.natDegree, q.coeff i * x ^ i := by
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    apply dvd_mul_of_dvd_left
    change y ∣ (p.scaleRoots y).coeff i
    rw [coeff_scaleRoots]
    exact dvd_mul_of_dvd_right (dvd_pow_self y (by omega)) _
  rw [eq_neg_of_add_eq_zero_right heq]
  exact dvd_neg.mpr hsum

/-- Integral-degree divisibility in the actual source domain. -/
theorem dvd_pow_of_integralDegreeLE
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] {d : ℕ}
    (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (x y : R) (hy : y ≠ 0)
    (hxy : algebraMap R K x / algebraMap R K y ∈ integralClosure R K) :
    y ∣ x ^ d := by
  let a : integralClosure R K := ⟨_, hxy⟩
  obtain ⟨p, hp, hpd, hpa⟩ := hdeg a
  have hroot : aeval (algebraMap R K x / algebraMap R K y) p = 0 := by
    simpa only [← aeval_algHom_apply, map_zero, Subalgebra.val_apply, a] using
      congrArg (integralClosure R K).val hpa
  have h := dvd_pow_natDegree_of_monic_aeval_div_eq_zero
    (IsFractionRing.injective R K) p hp x y hy hroot
  exact h.trans (pow_dvd_pow x hpd)

/-- The powered numerator is returned as a literal source element. -/
theorem exists_powered_numerator_return
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] {d : ℕ}
    (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (x y : R) (hy : y ≠ 0)
    (hxy : algebraMap R K x / algebraMap R K y ∈ integralClosure R K) :
    ∃ r : R, algebraMap R K r = (algebraMap R K x)^d / algebraMap R K y := by
  obtain ⟨r, hr⟩ := dvd_pow_of_integralDegreeLE R K hdeg x y hy hxy
  refine ⟨r, (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hy)).mpr ?_⟩
  rw [← map_pow, hr, map_mul, mul_comm]

/-- The same degree bound survives localization of the actual normalization. -/
theorem integralDegreeLE_normalization_localization
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K]
    (M : Submonoid R) (hM : M ≤ nonZeroDivisors R) {d : ℕ}
    (hdeg : IntegralDegreeLE R (integralClosure R K) d) :
    IntegralDegreeLE (Localization.subalgebra.ofField K M hM)
      (integralClosure (Localization.subalgebra.ofField K M hM) K) d := by
  let T := Localization.subalgebra.ofField K M hM
  intro z
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := T) M (z : K) z.property
  let a : integralClosure R K := ⟨algebraMap R K s * (z : K), by
    apply (mem_integralClosure_iff R K).mpr
    simpa only [Submonoid.smul_def, Algebra.smul_def] using hs⟩
  obtain ⟨p, hp, hpd, hpa⟩ := hdeg a
  let u : T := ⟨(algebraMap R K s)⁻¹, ⟨1, s, s.property, by simp⟩⟩
  let q : Polynomial T := (p.map (algebraMap R T)).scaleRoots u
  refine ⟨q, (monic_scaleRoots_iff u).mpr (hp.map _), ?_, ?_⟩
  · simpa only [q, natDegree_scaleRoots, hp.natDegree_map] using hpd
  · have haK : aeval (algebraMap R K s * (z : K)) p = 0 := by
      simpa only [← aeval_algHom_apply, map_zero, Subalgebra.val_apply, a] using
        congrArg (integralClosure R K).val hpa
    have haT : aeval (algebraMap R K s * (z : K))
        (p.map (algebraMap R T)) = 0 := by
      rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R T K)]
      exact haK
    have hq := scaleRoots_aeval_eq_zero (r := u) haT
    have hs0 : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero (hM s.property))
    have hqK : aeval (z : K) q = 0 := by
      change aeval ((algebraMap R K s)⁻¹ * (algebraMap R K s * (z : K))) q = 0 at hq
      simpa only [inv_mul_cancel_left₀ hs0] using hq
    apply Subtype.ext
    change (integralClosure T K).val (aeval z q) = (0 : K)
    rw [← aeval_algHom_apply]
    exact hqK

end HereditaryAtomicity
