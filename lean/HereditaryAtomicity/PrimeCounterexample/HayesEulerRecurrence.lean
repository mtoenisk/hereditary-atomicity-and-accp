import HereditaryAtomicity.PrimeCounterexample.HayesFactorDegrees

/-! # The Euler recurrence for two-ended Hayes characters -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset
open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

/-- Multiplication by the fixed prime power identifies its monic multiples of
specified degree with all possible monic cofactors, including the unit cofactor. -/
private theorem sum_hayesWeight_primePower_multiples {n t d a l r : ℕ}
    (P : MonicUnitPolynomials k d) (hdeg : a * d = t) (ht : t ≤ n)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) :
    let _ : Fintype (MonicUnitPolynomials k n) := Fintype.ofFinite _
    (∑ f : MonicUnitPolynomials k n, if P.val ^ a ∣ f.val then
      χ (Additive.ofMul (polynomialHayesClass l r f)) else 0) =
      χ (Additive.ofMul (polynomialHayesClass l r P)) ^ a * hayesLCoeff k l r χ (n-t) := by
  classical
  let (i : ℕ) : Fintype (MonicUnitPolynomials k i) := Fintype.ofFinite _
  let w {i : ℕ} (f : MonicUnitPolynomials k i) := χ (Additive.ofMul (polynomialHayesClass l r f))
  let D := {f : MonicUnitPolynomials k n // P.val ^ a ∣ f.val}
  let pp := P.val ^ a
  have hmon : pp.Monic := P.property.1.pow a
  have hc : pp.coeff 0 ≠ 0 := by
    change constantCoeff (P.val ^ a) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ P.property.2.2
  have hpp : pp.natDegree = t := by
    change (P.val ^ a).natDegree = t
    rw [natDegree_pow, P.property.2.1, hdeg]
  let insertPower (g : MonicUnitPolynomials k (n-t)) : D :=
    ⟨⟨pp * g.val, hmon.mul g.property.1, by
      rw [natDegree_mul hmon.ne_zero g.property.1.ne_zero, hpp, g.property.2.1]
      omega, by simpa using mul_ne_zero hc g.property.2.2⟩, ⟨g.val, rfl⟩⟩
  have bij : Function.Bijective insertPower := by
    constructor
    · intro f g he
      apply Subtype.ext
      exact mul_left_cancel₀ hmon.ne_zero (congrArg (fun z : D => z.val.val) he)
    · rintro ⟨f, g, he⟩
      change f.val = pp * g at he
      have hm : g.Monic := hmon.of_mul_monic_left (he ▸ f.property.1)
      have hg : g.natDegree = n-t := by
        have h := f.property.2.1
        rw [he, natDegree_mul hmon.ne_zero hm.ne_zero, hpp] at h
        omega
      have hg0 : g.coeff 0 ≠ 0 := by
        intro hz
        apply f.property.2.2
        rw [he, mul_coeff_zero, hz, mul_zero]
      exact ⟨⟨g, hm, hg, hg0⟩, Subtype.ext (Subtype.ext he.symm)⟩
  let e := Equiv.ofBijective insertPower bij
  change (∑ f : MonicUnitPolynomials k n, if P.val ^ a ∣ f.val then w f else 0) =
    w P ^ a * ∑ g : MonicUnitPolynomials k (n-t), w g
  calc
    _ = ∑ f : D, w f.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => by simp) _
    _ = ∑ g : MonicUnitPolynomials k (n-t), w P ^ a * w g := by
      symm
      apply Fintype.sum_equiv e
      intro g
      change _ = χ (Additive.ofMul (hayesClass l r (pp * g.val) (hmon.mul g.property.1)
        (by simpa using mul_ne_zero hc g.property.2.2)))
      rw [hayesClass_mul l r pp g.val hmon g.property.1 hc g.property.2.2]
      change _ = χ (Additive.ofMul (hayesClass l r (P.val ^ a) hmon hc *
        hayesClass l r g.val g.property.1 g.property.2.2))
      rw [hayesClass_pow l r P.val P.property.1 P.property.2.2 a, ofMul_mul, ofMul_pow, AddChar.map_add_eq_mul,
        AddChar.map_nsmul_eq_pow]
      rfl
    _ = _ := (Finset.mul_sum ..).symm

/-- Euler's logarithmic-derivative recurrence for a character of the two-ended
Hayes class group. Each prime power contributes its prime's degree. -/
theorem hayesLCoeff_euler_recurrence (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (n : ℕ) :
    (n : ℂ) * hayesLCoeff k l r χ n = ∑ j ∈ Finset.range n,
      hayesPrimePowerCoeff k l r χ (j+1) * hayesLCoeff k l r χ (n-(j+1)) := by
  classical
  let (d : ℕ) : Fintype (MonicUnitPolynomials k d) := Fintype.ofFinite _
  let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
  let w {d : ℕ} (f : MonicUnitPolynomials k d) := χ (Additive.ofMul (polynomialHayesClass l r f))
  let weight (f : MonicUnitPolynomials k n) (j d : ℕ) (P : MonicUnitPrime k d) :=
    (if P.val.val ^ ((j+1)/d) ∣ f.val then (d : ℂ) else 0) * w f
  change (n : ℂ) * (∑ f : MonicUnitPolynomials k n, w f) = _
  rw [Finset.mul_sum]
  calc
    _ = ∑ f : MonicUnitPolynomials k n, ∑ j ∈ range n, ∑ d ∈ (j+1).divisors,
        ∑ P : MonicUnitPrime k d, weight f j d P := by
      apply Finset.sum_congr rfl
      intro f _
      simpa only [Finset.sum_mul, weight] using
        congrArg (fun s : ℂ => s * w f) (monicUnit_degree_sum_primePowers_complex f)
    _ = ∑ j ∈ range n, ∑ d ∈ (j+1).divisors, ∑ P : MonicUnitPrime k d,
        ∑ f : MonicUnitPolynomials k n, weight f j d P := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j+1 ≤ n := Finset.mem_range.mp hj
      rw [hayesPrimePowerCoeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      let a := (j+1)/d
      have hdeg : a * d = j+1 := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
      calc
        _ = (d : ℂ) * ∑ f : MonicUnitPolynomials k n,
            if P.val.val ^ a ∣ f.val then w f else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          change (if P.val.val ^ a ∣ f.val then (d : ℂ) else 0) * w f =
            (d : ℂ) * (if P.val.val ^ a ∣ f.val then w f else 0)
          by_cases hf : P.val.val ^ a ∣ f.val <;> simp [hf]
        _ = _ := congrArg ((d : ℂ) * ·) (sum_hayesWeight_primePower_multiples P.val hdeg hjn χ)

end HereditaryAtomicity.PrimeCounterexample
