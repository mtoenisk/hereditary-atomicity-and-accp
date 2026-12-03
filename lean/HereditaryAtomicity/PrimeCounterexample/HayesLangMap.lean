import HereditaryAtomicity.PrimeCounterexample.HayesBaseChange
import HereditaryAtomicity.PrimeCounterexample.HayesLangPolynomial
import HereditaryAtomicity.PrimeCounterexample.LangFibres

/-!
# Lang surjectivity on the two-ended Hayes group

The equation lifts coefficient by coefficient on both truncated local factors.
At infinity, the chosen solution has constant coefficient one.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

variable {Ω : Type*} [Field Ω]

private theorem truncatedConstant_eq_coeff (r : ℕ) (a : Ω[X]) :
    truncatedConstant Ω r (AdjoinRoot.mk _ a) = a.coeff 0 := by
  simp [truncatedConstant, coeff_zero_eq_eval_zero]

private theorem lang_factor_of_polynomial (φ : Ω →+* Ω) (r : ℕ) {a s : Ω[X]}
    (he : ∀ i < r + 1, (s.map φ).coeff i = (a * s).coeff i) :
    truncatedCoefficientsMap φ r (AdjoinRoot.mk _ s) = AdjoinRoot.mk _ a * AdjoinRoot.mk _ s := by
  rw [truncatedCoefficientsMap_mk, ← map_mul, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
  simpa only [coeff_sub, sub_eq_zero] using he

variable [IsAlgClosed Ω] {q : ℕ}

/-- The coefficientwise Frobenius Lang map is surjective on the entire
geometric Hayes class group, including the normalization at infinity. -/
theorem hayesLang_surjective (hq : 2 ≤ q) (φ : Ω →+* Ω) (hφ : ∀ z : Ω, φ z = z ^ q)
    (l r : ℕ) : Function.Surjective (langHom (hayesClassMap φ l r)) := by
  rintro ⟨u, v⟩
  obtain ⟨a, ha⟩ := AdjoinRoot.mk_surjective u.val.val
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective v.val
  have hau : a.coeff 0 = 1 := by
    rw [← truncatedConstant_eq_coeff l, ha]
    exact congrArg Units.val u.property
  have hbv : b.coeff 0 ≠ 0 := by
    rw [← truncatedConstant_eq_coeff r, hb]
    exact (v.isUnit.map (truncatedConstant Ω r)).ne_zero
  obtain ⟨s, hs, hsa⟩ := exists_lang_polynomial_constant_one hq φ hφ a hau l
  obtain ⟨t, ht, htb⟩ := exists_lang_polynomial_nonzero_constant hq φ hφ b hbv r
  let x : HayesClassGroup Ω l r :=
    (⟨(isUnit_truncated_mk l (f := s) (hs.trans_ne one_ne_zero)).unit, by
      apply Units.ext
      exact (truncatedConstant_eq_coeff l s).trans hs⟩, (isUnit_truncated_mk r ht).unit)
  refine ⟨x, div_eq_iff_eq_mul.mpr (Prod.ext ?_ ?_)⟩
  · apply Subtype.ext
    apply Units.ext
    change truncatedCoefficientsMap φ l (AdjoinRoot.mk _ s) = u.val.val * AdjoinRoot.mk _ s
    rw [← ha]
    exact lang_factor_of_polynomial φ l hsa
  · apply Units.ext
    change truncatedCoefficientsMap φ r (AdjoinRoot.mk _ t) = v.val * AdjoinRoot.mk _ t
    rw [← hb]
    exact lang_factor_of_polynomial φ r htb

end HereditaryAtomicity.PrimeCounterexample
