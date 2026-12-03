import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Residue degree at the wild boundary of a balanced split

In a balanced cover a normalized coordinate can acquire a purely inseparable residue
even though the extension of fraction fields is separable. In the two residue
cases the coordinate's `p`th power agrees, to positive order, with an old
unit whose residue lies outside the `p`th powers.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open Polynomial IsDedekindDomain

/-- In a residue field a non-`p`th power remains one after raising it to
an exponent coprime to `p`. This applies to the leading coefficient in
the case where the first exceptional term is the leading term itself. -/
theorem not_prime_root_of_coprime_power {k : Type*} [Field k] {p n : ℕ}
    (hp : p.Prime) (hn : n.Coprime p) {c : k} (hc : ∀ a : k, a ^ p ≠ c) :
    ∀ a : k, a ^ p ≠ c ^ n := by
  intro a ha
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h, hp.ne_zero])
  have hab : (n : ℤ) * n.gcdA p + (p : ℤ) * n.gcdB p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hn.gcd_eq_one, Nat.cast_one]
  apply hc (a ^ n.gcdA p * c ^ n.gcdB p)
  calc
    (a ^ n.gcdA p * c ^ n.gcdB p) ^ p =
        (a ^ p) ^ n.gcdA p * c ^ ((p : ℤ) * n.gcdB p) := by
      rw [mul_pow, zpow_mul', ← zpow_natCast (a ^ n.gcdA p), zpow_comm, zpow_natCast,
        zpow_natCast]
    _ = c ^ ((n : ℤ) * n.gcdA p) * c ^ ((p : ℤ) * n.gcdB p) := by
      rw [ha, zpow_mul c (n : ℤ) (n.gcdA p), zpow_natCast]
    _ = c := by rw [← zpow_add₀ hc0, hab, zpow_one]

/-- A root of a prime-degree binomial with no root in the ground field has
that binomial as its minimal polynomial, and its degree divides the extension
degree. -/
theorem minpoly_and_dvd_finrank_of_prime_root {k l : Type*} [Field k] [Field l]
    [Algebra k l] {p : ℕ} (hp : p.Prime) {c : k} {t : l}
    (hc : ∀ a : k, a ^ p ≠ c) (ht : t ^ p = algebraMap k l c) :
    minpoly k t = X ^ p - C c ∧ p ∣ Module.finrank k l := by
  have hmon := monic_X_pow_sub_C c hp.ne_zero
  have hroot : aeval t (X ^ p - C c) = 0 := by simp [ht]
  have hmin := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hc)
    hroot hmon
  refine ⟨hmin.symm, ?_⟩
  simpa only [← hmin, natDegree_X_pow_sub_C] using
    (minpoly.degree_dvd (show IsIntegral k t from ⟨_, hmon, hroot⟩))

/-- A congruence at a prime produces the residue extension of degree
divisible by `p`. The old residue may be imperfect. -/
theorem dvd_inertiaDeg_of_prime_root_mod {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (P : Ideal A) (Q : Ideal B) [P.IsPrime] [Q.IsPrime] [Q.LiesOver P]
    {p : ℕ} (hp : p.Prime) (a : A) (b : B)
    (ha : ∀ c : P.ResidueField, c ^ p ≠ algebraMap A _ a)
    (hb : b ^ p - algebraMap A B a ∈ Q) : p ∣ Q.inertiaDeg A := by
  let ρ := Ideal.ResidueField.map P Q (algebraMap A B) (Q.over_def P)
  let := ρ.toAlgebra
  let := ((algebraMap B Q.ResidueField).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B Q.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower A P.ResidueField Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a => (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm
  rw [Ideal.inertiaDeg_eq_of_isFractionRing P Q P.ResidueField Q.ResidueField]
  apply (minpoly_and_dvd_finrank_of_prime_root hp (t := algebraMap B Q.ResidueField b) ha ?_).2
  have h := Ideal.algebraMap_residueField_eq_zero.mpr hb
  rw [map_sub, map_pow, sub_eq_zero] at h
  exact h.trans (Ideal.ResidueField.map_algebraMap P Q _ _ a).symm

section Valuation

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (v : HeightOneSpectrum A)

/-- The residue of an integral element of the fraction field at a height-one
prime, evaluated on an affine approximation of positive order. -/
noncomputable def boundaryResidue {x : K} (hx : v.valuation K x ≤ 1) : v.asIdeal.ResidueField :=
  algebraMap A _ (v.exists_valuation_sub_lt_of_integer hx 1).choose

/-- Any positive-order affine approximation computes this residue. -/
theorem boundaryResidue_eq {x : K} (hx : v.valuation K x ≤ 1) {a : A}
    (ha : v.valuation K (algebraMap A K a - x) < 1) :
    boundaryResidue v hx = algebraMap A _ a := by
  let b := (v.exists_valuation_sub_lt_of_integer hx 1).choose
  have hb : v.valuation K (algebraMap A K b - x) < 1 :=
    (v.exists_valuation_sub_lt_of_integer hx 1).choose_spec
  change algebraMap A v.asIdeal.ResidueField b = _
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.algebraMap_residueField_eq_zero, ← v.valuation_lt_one_iff_mem (K := K)]
  change v.valuation K (algebraMap A K (b-a)) < 1
  rw [map_sub, ← sub_sub_sub_cancel_right (algebraMap A K b) (algebraMap A K a) x]
  exact (v.valuation K).map_sub _ _ |>.trans_lt (max_lt hb ha)

/-- The affine representative of a normalized element can be raised to a
power before passing to the residue field. -/
theorem boundaryResidue_pow {x : K} (hx : v.valuation K x ≤ 1) (n : ℕ)
    (hxn : v.valuation K (x ^ n) ≤ 1) :
    boundaryResidue v hxn = (boundaryResidue v hx) ^ n := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have ha' : v.valuation K (algebraMap A K a - x) < 1 := ha
  rw [boundaryResidue_eq v hx ha', ← map_pow]
  apply boundaryResidue_eq
  rw [map_pow]
  induction n with
  | zero => simp
  | succ n ih =>
      have hi := ih (by rw [map_pow]; exact pow_le_one₀ zero_le hx)
      let t := algebraMap A K a
      have ht : v.valuation K t ≤ 1 := v.valuation_le_one a
      calc
        v.valuation K (t ^ (n+1) - x ^ (n+1)) =
            v.valuation K ((t^n-x^n)*t + (t-x)*x^n) := by congr 1; ring
        _ ≤ max _ _ := (v.valuation K).map_add _ _
        _ < 1 := by
          rw [map_mul, map_mul, map_pow]
          exact max_lt ((mul_le_of_le_one_right zero_le ht).trans_lt hi)
            ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt ha')

variable {B E : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

/-- If the `p`th power of a new field element is close to an old unit with
non-`p`th-power residue, then `p` divides the inertia degree of the actual
prime upstairs. Both field elements may have denominators in their affine
rings. -/
theorem dvd_inertiaDeg_of_valuation_close {p : ℕ} [Fact p.Prime] [CharP E p]
    {x : K} (hx : v.valuation K x = 1)
    (hres : ∀ a : v.asIdeal.ResidueField, a ^ p ≠ boundaryResidue v hx.le)
    {y : E} (hclose : w.valuation E (y ^ p - algebraMap K E x) < 1) :
    p ∣ w.asIdeal.inertiaDeg A := by
  let V := w.valuation E
  have hp : p.Prime := Fact.out
  have hx' : V (algebraMap K E x) = 1 := by
    change w.valuation E (algebraMap K E x) = 1
    rw [← v.valuation_liesOver E w x, hx, one_pow]
  have hy : V y ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp
    rw [← map_pow]
    calc
      V (y ^ p) = V ((y ^ p - algebraMap K E x) + algebraMap K E x) := by rw [sub_add_cancel]
      _ ≤ max _ _ := V.map_add _ _
      _ ≤ 1 := max_le hclose.le hx'.le
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx.le 1
  have ha' : v.valuation K (algebraMap A K a - x) < 1 := ha
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer hy 1
  apply dvd_inertiaDeg_of_prime_root_mod v.asIdeal w.asIdeal hp a b
  · rwa [← boundaryResidue_eq v hx.le ha']
  rw [← w.valuation_lt_one_iff_mem (K := E)]
  change V (algebraMap B E (b ^ p - algebraMap A B a)) < 1
  rw [map_sub, map_pow,
    ← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A K E]
  have hb' : V ((algebraMap B E b)^p - y^p) < 1 := by
    rw [← sub_pow_char, map_pow]
    exact pow_lt_one₀ zero_le hb hp.ne_zero
  have haE : V (algebraMap K E (algebraMap A K a) - algebraMap K E x) < 1 := by
    change w.valuation E _ < 1
    rw [← map_sub, ← v.valuation_liesOver E w]
    exact pow_lt_one₀ zero_le ha'
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)
  calc
    V ((algebraMap B E b)^p - algebraMap K E (algebraMap A K a)) =
        V ((((algebraMap B E b)^p - y^p) + (y^p - algebraMap K E x)) -
          (algebraMap K E (algebraMap A K a) - algebraMap K E x)) := by congr 1; abel
    _ ≤ max _ _ := V.map_sub _ _
    _ < 1 := max_lt ((V.map_add _ _).trans_lt (max_lt hb' hclose)) haE

end Valuation

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
