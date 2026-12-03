import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Transporting integral ideal roots to fractional ideals and classes

The root construction for integral ideals is an explicit input. Clearing the
denominator of an invertible fractional ideal gives an invertible integral
numerator and an invertible principal denominator ideal. Roots of those two
ideals give a root of the original fractional ideal, without an additional
perfectness hypothesis. Recursive choice gives compatible roots, and the
actual quotient map gives roots in the ideal class group.
-/

noncomputable section
namespace HereditaryAtomicity

open scoped nonZeroDivisors

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Roots of every invertible integral ideal give roots of every invertible
fractional ideal. The denominator ideal is included in the root hypothesis,
so no separate assumption on roots in the fraction field is needed. -/
theorem fractionalIdealUnit_pow_surjective_of_integral_roots (p : ℕ)
    (hroot : ∀ (I : Ideal D), IsUnit (I : FractionalIdeal D⁰ (FractionRing D)) →
      ∃ H : (FractionalIdeal D⁰ (FractionRing D))ˣ,
        (H : FractionalIdeal D⁰ (FractionRing D)) ^ p = I) :
    Function.Surjective (fun H : (FractionalIdeal D⁰ (FractionRing D))ˣ => H ^ p) := by
  intro J
  let d : (FractionRing D)ˣ := Units.mk0
    (algebraMap D (FractionRing D) (J : FractionalIdeal D⁰ (FractionRing D)).den)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (J : FractionalIdeal D⁰ (FractionRing D)).den.property)
  let P : (FractionalIdeal D⁰ (FractionRing D))ˣ := toPrincipalIdeal D (FractionRing D) d
  have hP : (P : FractionalIdeal D⁰ (FractionRing D)) =
      (Ideal.span {((J : FractionalIdeal D⁰ (FractionRing D)).den : D)} : Ideal D) := by
    simp only [P, coe_toPrincipalIdeal, d, Units.val_mk0,
      FractionalIdeal.coeIdeal_span_singleton]
  obtain ⟨N, hN⟩ := hroot (J : FractionalIdeal D⁰ (FractionRing D)).num
    (FractionalIdeal.isUnit_num.mpr J.isUnit)
  obtain ⟨Q, hQ⟩ := hroot
    (Ideal.span {((J : FractionalIdeal D⁰ (FractionRing D)).den : D)})
    (hP ▸ P.isUnit)
  have hN' : N ^ p = P * J := by
    apply Units.ext
    change (N : FractionalIdeal D⁰ (FractionRing D)) ^ p =
      (P : FractionalIdeal D⁰ (FractionRing D)) * (J : FractionalIdeal D⁰ (FractionRing D))
    rw [hN]
    simpa only [P, coe_toPrincipalIdeal, d, Units.val_mk0] using
      (FractionalIdeal.den_mul_self_eq_num' D⁰ (FractionRing D) J).symm
  have hQ' : Q ^ p = P := by
    apply Units.ext
    exact hQ.trans hP.symm
  refine ⟨Q⁻¹ * N, ?_⟩
  change (Q⁻¹ * N) ^ p = J
  rw [mul_pow, inv_pow, hQ', hN', inv_mul_cancel_left]

/-- One compatible tower of roots for an arbitrary invertible fractional
ideal, with every iterated power equal to the original ideal. -/
theorem exists_fractionalIdealUnit_root_tower_of_integral_roots (p : ℕ)
    (hroot : ∀ (I : Ideal D), IsUnit (I : FractionalIdeal D⁰ (FractionRing D)) →
      ∃ H : (FractionalIdeal D⁰ (FractionRing D))ˣ,
        (H : FractionalIdeal D⁰ (FractionRing D)) ^ p = I)
    (I : (FractionalIdeal D⁰ (FractionRing D))ˣ) :
    ∃ J : ℕ → (FractionalIdeal D⁰ (FractionRing D))ˣ,
      J 0 = I ∧ (∀ n, J (n + 1) ^ p = J n) ∧ ∀ n, J n ^ (p ^ n) = I := by
  have hs := fractionalIdealUnit_pow_surjective_of_integral_roots p hroot
  choose r hr using hs
  let J : ℕ → (FractionalIdeal D⁰ (FractionRing D))ˣ := fun n => (r^[n]) I
  have hstep (n : ℕ) : J (n + 1) ^ p = J n := by
    simpa only [J, Function.iterate_succ_apply'] using hr (J n)
  refine ⟨J, rfl, hstep, ?_⟩
  intro n
  induction n with
  | zero => simp [J]
  | succ n ih =>
      rw [pow_succ', pow_mul, hstep, ih]

/-- The power map on the actual ideal class group is surjective whenever
every invertible integral ideal has a fractional ideal root. -/
theorem classGroup_pow_surjective_of_integral_roots (p : ℕ)
    (hroot : ∀ (I : Ideal D), IsUnit (I : FractionalIdeal D⁰ (FractionRing D)) →
      ∃ H : (FractionalIdeal D⁰ (FractionRing D))ˣ,
        (H : FractionalIdeal D⁰ (FractionRing D)) ^ p = I) :
    Function.Surjective (fun c : ClassGroup D => c ^ p) := by
  rintro ⟨I⟩
  obtain ⟨J, hJ⟩ := fractionalIdealUnit_pow_surjective_of_integral_roots p hroot I
  refine ⟨ClassGroup.mk (FractionRing D) J, ?_⟩
  exact (map_pow (ClassGroup.mk (FractionRing D)) J p).symm.trans
    ((congrArg (ClassGroup.mk (FractionRing D)) hJ).trans
      (ClassGroup.Quot_mk_eq_mk I).symm)

end HereditaryAtomicity
