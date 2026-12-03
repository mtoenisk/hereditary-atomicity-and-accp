import HereditaryAtomicity.CharTwoCounterexample.FactorCover
import Mathlib.Algebra.CharP.Invertible

/-!
# Finite étale balanced splits in prime characteristic

In the cover with equations `BC = f` and `B^m + C^n = 1`, the Jacobian
is the constant `-m` whenever `m+n` vanishes in the base. The coordinate
algebra and its finite free basis are those of the binary construction.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open HereditaryAtomicity.CharTwoCounterexample
open MvPolynomial

namespace BalancedCover

variable {A : Type*} [CommRing A]

/-- The determinant of the two relations reduces to a constant in the
coordinate algebra once the sum of the exponents is zero in the base. -/
theorem jacobian_eq_neg (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hsum : (m : A) + (n : A) = 0) :
    (FactorCover.prePresentation f m n).jacobian = -(m : FactorCover.Ring f m n) := by
  classical
  let P := FactorCover.prePresentation f m n
  change P.jacobian = _
  have h0 : P.relation 0 = X 0 * X 1 - MvPolynomial.C f := rfl
  have h1 : P.relation 1 = X 0 ^ m + X 1 ^ n - 1 := rfl
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hdet : P.jacobiMatrix.det = (n : MvPolynomial (Fin 2) A) * X 1 ^ n - (m : MvPolynomial (Fin 2) A) * X 0 ^ m := by
    rw [Matrix.det_fin_two]
    simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, h0, h1]
    change pderiv (0 : Fin 2) (X 0 * X 1 - MvPolynomial.C f) * pderiv 1 (X 0 ^ m + X 1 ^ n - 1) -
      pderiv 0 (X 0 ^ m + X 1 ^ n - 1) * pderiv 1 (X 0 * X 1 - MvPolynomial.C f) = _
    simp [← pow_succ', hm', hn', mul_left_comm, mul_comm]
  have hrel := P.toPresentation.aeval_val_relation (1 : Fin 2)
  rw [h1, map_sub, map_one, sub_eq_zero, map_add, map_pow, map_pow] at hrel
  have hcast : (n : FactorCover.Ring f m n) = -(m : FactorCover.Ring f m n) := by
    have h := congrArg (algebraMap A (FactorCover.Ring f m n)) hsum
    simpa only [map_add, map_natCast, map_zero, add_eq_zero_iff_neg_eq, eq_comm] using h
  rw [P.jacobian_eq_jacobiMatrix_det, hdet, P.algebraMap_eq, map_sub, map_mul, map_mul,
    map_natCast, map_natCast, map_pow, map_pow, hcast]
  change -(m : FactorCover.Ring f m n) * (aeval P.val (X 1)) ^ n -
    (m : FactorCover.Ring f m n) * (aeval P.val (X 0)) ^ m = -m
  linear_combination -(m : FactorCover.Ring f m n) * hrel

/-- A balanced split is étale over every input ring of prime characteristic. -/
theorem etale (p : ℕ) [Fact p.Prime] [CharP A p] (f : A) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n) :
    Algebra.Etale A (FactorCover.Ring f m n) := by
  have hzero : (m : A) + n = 0 := by
    rw [← Nat.cast_add]
    exact (CharP.cast_eq_zero_iff A p _).mpr hsum
  have hu : IsUnit (m : A) := (CharP.isUnit_natCast_iff Fact.out).mpr hm'
  have hu' : IsUnit (m : FactorCover.Ring f m n) := by
    simpa using hu.map (algebraMap A (FactorCover.Ring f m n))
  let P : Algebra.SubmersivePresentation A (FactorCover.Ring f m n) (Fin 2) (Fin 2) :=
    { FactorCover.prePresentation f m n with
      jacobian_isUnit := (jacobian_eq_neg f hm hn hzero) ▸ hu'.neg }
  let := P.isStandardSmoothOfRelativeDimension (n := 0) (by simp [Algebra.Presentation.dimension])
  infer_instance

/-- The same presented cover is finite, free of the indicated rank, and étale. -/
theorem finite_free_etale [Nontrivial A] (p : ℕ) [Fact p.Prime] [CharP A p] (f : A)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n) :
    Module.Finite A (FactorCover.Ring f m n) ∧ Module.Free A (FactorCover.Ring f m n) ∧
      Module.finrank A (FactorCover.Ring f m n) = m + n ∧ Algebra.Etale A (FactorCover.Ring f m n) :=
  ⟨FactorCover.finite f m n hm hn, (FactorCover.free_and_finrank f hm hn).1,
    (FactorCover.free_and_finrank f hm hn).2, etale p f hm hn hm' hsum⟩

/-- At any zero of the input, the two coordinate specializations give
a lift on which the first child survives and a lift on which the second does. -/
theorem zero_fibre_lifts {S : Type*} [CommRing S] (φ : A →+* S) {f : A}
    (hf : φ f = 0) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ left right : FactorCover.Ring f m n →+* S,
      left.comp (algebraMap A _) = φ ∧ right.comp (algebraMap A _) = φ ∧
      left (FactorCover.B f m n) = 1 ∧ left (FactorCover.C f m n) = 0 ∧
      right (FactorCover.B f m n) = 0 ∧ right (FactorCover.C f m n) = 1 := by
  let := φ.toAlgebra
  have hzero : algebraMap A S f = 0 := hf
  let left := FactorCover.lift f m n (1 : S) 0 (by simp [hzero]) (by simp [hn.ne'])
  let right := FactorCover.lift f m n (0 : S) 1 (by simp [hzero]) (by simp [hm.ne'])
  exact ⟨left.toRingHom, right.toRingHom, RingHom.ext left.commutes, RingHom.ext right.commutes,
    FactorCover.lift_B .., FactorCover.lift_C .., FactorCover.lift_B .., FactorCover.lift_C ..⟩

/-- The derivative of the old input determines the derivatives of both
children of an all-prime balanced split. -/
theorem coordinate_differentials {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (p : ℕ) [Fact p.Prime] [CharP S p] (d : Derivation k S S) {b c : S} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n)
    (hrel : b ^ m + c ^ n = 1) :
    d b = c ^ (n - 1) * d (b * c) ∧ d c = b ^ (m - 1) * d (b * c) := by
  have hcast : (n : S) = -m := by
    have hzero := (CharP.cast_eq_zero_iff S p (m + n)).mpr hsum
    rwa [Nat.cast_add, add_eq_zero_iff_neg_eq, eq_comm] at hzero
  have hdb := congrArg d hrel
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hcast, Derivation.map_one_eq_zero] at hdb
  have hu : IsUnit (m : S) := (CharP.isUnit_natCast_iff Fact.out).mpr hm'
  have hder : b ^ (m - 1) * d b = c ^ (n - 1) * d c := by
    apply hu.mul_right_inj.mp
    linear_combination hdb
  rw [← Nat.sub_add_cancel hm, pow_succ, ← Nat.sub_add_cancel hn, pow_succ] at hrel
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  constructor
  · linear_combination (d b) * -hrel + b * hder
  · linear_combination (d c) * -hrel - c * hder

/-- Any derivation detecting the input also rules out a p-th root of either
child in the same domain. -/
theorem coordinates_not_powers {k S : Type*} [CommRing k] [CommRing S] [IsDomain S]
    [Algebra k S] (p : ℕ) [Fact p.Prime] [CharP S p] (d : Derivation k S S)
    {b c : S} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m)
    (hsum : p ∣ m + n) (hrel : b ^ m + c ^ n = 1) (hd : d (b * c) ≠ 0) :
    (∀ z : S, z ^ p ≠ b) ∧ (∀ z : S, z ^ p ≠ c) := by
  have hbc : b * c ≠ 0 := by
    rintro h
    exact hd (by simp [h])
  obtain ⟨hb, hc⟩ := coordinate_differentials p d hm hn hm' hsum hrel
  have detects (x : S) (hx : d x ≠ 0) (z : S) : z ^ p ≠ x := by
    rintro rfl
    exact hx (by simp [Derivation.leibniz_pow, nsmul_eq_mul])
  exact ⟨detects b (hb ▸ mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul hbc)) hd),
    detects c (hc ▸ mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hbc)) hd)⟩

end BalancedCover

end HereditaryAtomicity.PrimeCounterexample
