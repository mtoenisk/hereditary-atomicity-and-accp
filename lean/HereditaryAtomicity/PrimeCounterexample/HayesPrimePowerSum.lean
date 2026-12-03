import HereditaryAtomicity.PrimeCounterexample.HayesLPolynomial
import HereditaryAtomicity.PrimeCounterexample.FrobeniusRootOrbits
import Mathlib.NumberTheory.Divisors

/-!
# Exact prime-power expansion of finite extension character sums

Partition the nonzero elements of the degree-`N` extension by their monic
minimal polynomial. A prime of degree `d` occurs exactly `d` times when
`d` divides `N`. This gives the prime-power side of the Euler identity.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset
open scoped Classical

abbrev MonicUnitPrime (k : Type*) [Field k] (d : ℕ) :=
  {f : MonicUnitPolynomials k d // Irreducible f.val}

variable {k : Type*} [Field k]

/-- Weighted monic prime powers of total degree `N` in the Hayes group. -/
noncomputable def hayesPrimePowerCoeff (k : Type*) [Field k] [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (N : ℕ) : ℂ :=
  let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
  ∑ d ∈ N.divisors, (d : ℂ) * ∑ P : MonicUnitPrime k d,
    χ (Additive.ofMul (polynomialHayesClass l r P.val)) ^ (N / d)

theorem hayesClass_pow (l r : ℕ) (f : k[X]) (hm : f.Monic) (hc : f.coeff 0 ≠ 0) (n : ℕ) :
    hayesClass l r (f ^ n) (hm.pow n)
      (by rw [← constantCoeff_apply, map_pow]; exact pow_ne_zero n hc) = hayesClass l r f hm hc ^ n := by
  induction n with
  | zero =>
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      change AdjoinRoot.mk _ (f ^ 0).reverse = _
      rw [pow_zero, ← C_1, reverse_C, C_1, map_one]
      rfl
    · apply Units.ext
      change AdjoinRoot.mk _ (f ^ 0) = _
      rw [pow_zero, map_one]
      rfl
  | succ n ih =>
    have hcn : (f ^ n).coeff 0 ≠ 0 := by
      rw [← constantCoeff_apply, map_pow]
      exact pow_ne_zero _ hc
    simpa only [pow_succ, ← ih] using hayesClass_mul l r (f ^ n) f (hm.pow n) hm hcn hc

private abbrev DivisorPrimes (k : Type*) [Field k] (N : ℕ) :=
  (d : (↑N.divisors : Set ℕ)) × MonicUnitPrime k d.val

private def underlyingPrime {N : ℕ} (P : DivisorPrimes k N) : k[X] := P.2.val.val

private theorem underlyingPrime_injective (N : ℕ) :
    Function.Injective (underlyingPrime (k := k) (N := N)) := by
  rintro ⟨⟨d, hd⟩, ⟨⟨f, hf⟩, hfirr⟩⟩ ⟨⟨e, he⟩, ⟨⟨g, hg⟩, hgirr⟩⟩ h
  change f = g at h
  subst g
  have hde : d = e := hf.2.1.symm.trans hg.2.1
  subst e
  rfl

variable [Fintype k] {F : Type*} [Field F] [Fintype F] [Algebra k F]

private noncomputable def primeOfUnit {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (t : Fˣ) : DivisorPrimes k N := by
  let f := minpoly k (t : F)
  have hint := Algebra.IsIntegral.isIntegral (R := k) (t : F)
  have hi := minpoly.irreducible hint
  have hd : f.natDegree ∣ N := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
    (minpoly.dvd k (t : F) (by simp [Nat.card_eq_fintype_card, ← hcard, FiniteField.pow_card]))
  exact ⟨⟨f.natDegree, Nat.mem_divisors.mpr ⟨hd, hN.ne'⟩⟩,
    ⟨⟨f, minpoly.monic hint, rfl, minpoly.coeff_zero_ne_zero hint t.ne_zero⟩, hi⟩⟩

private theorem card_unit_prime_fibre {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (P : DivisorPrimes k N) :
    Nat.card {t : Fˣ // primeOfUnit hN hcard t = P} = P.1.val := by
  let f := underlyingPrime P
  have hm := P.2.val.property.1
  have hd : f.natDegree = P.1.val := P.2.val.property.2.1
  have hc : f.coeff 0 ≠ 0 := P.2.val.property.2.2
  have hi : Irreducible f := P.2.property
  have hsplit := irreducible_splits_of_card_pow hi (hd ▸ Nat.dvd_of_mem_divisors P.1.property) hcard
  have hne (x : f.rootSet F) : x.val ≠ 0 := by
    have hx := (mem_rootSet_of_ne hi.ne_zero).mp x.property
    intro he
    rw [he, ← coeff_zero_eq_aeval_zero'] at hx
    exact hc ((algebraMap k F).injective (hx.trans (map_zero _).symm))
  let e : {t : Fˣ // primeOfUnit hN hcard t = P} ≃ f.rootSet F :=
    { toFun := fun t => ⟨t.val.val, (mem_rootSet_of_ne hi.ne_zero).mpr (by
        have h := congrArg underlyingPrime t.property
        change minpoly k (t.val : F) = f at h
        rw [← h, minpoly.aeval])⟩
      invFun := fun x => ⟨Units.mk0 x.val (hne x), underlyingPrime_injective N
        (minpoly.eq_of_irreducible_of_monic hi ((mem_rootSet_of_ne hi.ne_zero).mp x.property) hm).symm⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hsplit, hd]

/-- Extension-field character sums count the genuine prime powers, with
each prime weighted by exactly its degree. -/
theorem sum_extensionPointClass_eq_primePowers {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) :
    ∑ t : Fˣ, χ (extensionPointClass k N l r t) = hayesPrimePowerCoeff k l r χ N := by
  let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
  let cls := primeOfUnit hN hcard
  let w (P : DivisorPrimes k N) := χ (Additive.ofMul (polynomialHayesClass l r P.2.val)) ^ (N / P.1.val)
  have hterm (t : Fˣ) : χ (extensionPointClass k N l r t) = w (cls t) := by
    let f := minpoly k (t : F)
    have hint := Algebra.IsIntegral.isIntegral (R := k) (t : F)
    have he := congrArg (fun a : HayesClassGroup k l r => χ (Additive.ofMul a))
      (hayesClass_pow l r f (minpoly.monic hint) (minpoly.coeff_zero_ne_zero hint t.ne_zero)
        (N / f.natDegree))
    simpa only [extensionPointClass, extensionPointPolynomial, w, cls, primeOfUnit,
      polynomialHayesClass, f, ofMul_pow, AddChar.map_nsmul_eq_pow] using he
  calc
    _ = ∑ t : Fˣ, w (cls t) := Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ u : (P : DivisorPrimes k N) × {t // cls t = P}, w u.1 := by
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv cls).symm
      intro t
      rfl
    _ = ∑ P : DivisorPrimes k N, (P.1.val : ℂ) * w P := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro P _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
      rw [show Nat.card {t // cls t = P} = P.1.val from card_unit_prime_fibre hN hcard P]
    _ = hayesPrimePowerCoeff k l r χ N := by
      rw [Fintype.sum_sigma]
      unfold hayesPrimePowerCoeff
      rw [← N.divisors.sum_attach, Finset.attach_eq_univ]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]

end HereditaryAtomicity.PrimeCounterexample
