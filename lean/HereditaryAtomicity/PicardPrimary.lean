import Mathlib.GroupTheory.Exponent

/-!
# Bounded exponent and surjective prime powering

The group-theoretic consequence required for the primary-component criterion: if p-th
powering is surjective and a positive common annihilator exists, the actual
exponent is prime to p. Consequently all p-primary torsion vanishes.

The argument works for monoids, so in particular for the actual ideal class
group. The separate arithmetic construction supplies power surjectivity.
No equivalence with the absence of Prüfer subgroups is claimed here.
-/

namespace HereditaryAtomicity

variable {G : Type*} [Monoid G]

/-- Surjective prime powering makes a nonzero actual exponent coprime to that
prime: otherwise dividing the exponent by p gives a smaller annihilator. -/
theorem exponent_coprime_of_surjective_pow (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun g : G => g ^ p))
    (he : Monoid.exponent G ≠ 0) : (Monoid.exponent G).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨n, hen⟩
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact he (by simp only [hen, hz, mul_zero])
  have hkill (g : G) : g ^ n = 1 := by
    obtain ⟨a, rfl⟩ := hsurj g
    rw [← pow_mul, ← hen]
    exact Monoid.pow_exponent_eq_one a
  have hmin := Monoid.exponent_min' n hn hkill
  rw [hen] at hmin
  have hlt : n < p * n := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hn
  exact (not_lt_of_ge hmin) hlt

/-- An explicit positive common bound and surjective p-th powering produce
a positive annihilator coprime to p, namely the actual exponent. -/
theorem exists_coprime_annihilator_of_surjective_pow (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun g : G => g ^ p))
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ g : G, g ^ h = 1) :
    ∃ h : ℕ, 0 < h ∧ h.Coprime p ∧ ∀ g : G, g ^ h = 1 := by
  have he : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero.mpr hbound
  exact ⟨Monoid.exponent G, Nat.pos_of_ne_zero he,
    exponent_coprime_of_surjective_pow p hp hsurj he, Monoid.pow_exponent_eq_one⟩

/-- The required PRIMARY consequence: bounded exponent and surjective
p-th powering leave no nontrivial element killed by p. -/
theorem eq_one_of_pow_eq_one_of_surjective_pow (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun g : G => g ^ p))
    (he : Monoid.exponent G ≠ 0) (g : G) (hg : g ^ p = 1) : g = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (exponent_coprime_of_surjective_pow p hp hsurj he)
    (Monoid.order_dvd_exponent g) (orderOf_dvd_of_pow_eq_one hg)

/-- In fact every p-primary torsion element is trivial under the same two
hypotheses; no Prüfer-group classification is needed for this consequence. -/
theorem eq_one_of_prime_pow_eq_one_of_surjective_pow (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun g : G => g ^ p))
    (he : Monoid.exponent G ≠ 0) (g : G) (n : ℕ) (hg : g ^ (p ^ n) = 1) : g = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes
    ((exponent_coprime_of_surjective_pow p hp hsurj he).pow_right n)
    (Monoid.order_dvd_exponent g) (orderOf_dvd_of_pow_eq_one hg)

end HereditaryAtomicity
