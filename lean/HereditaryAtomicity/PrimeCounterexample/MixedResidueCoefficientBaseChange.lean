import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootFrobenius

/-! # Numbered residue coefficients under finite-field base change

When the extension degree of the base is one modulo the old residue degree,
the two relative Frobenius generators act identically on embedded old
coefficients. This compares corresponding conjugates of entire polynomials.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedResidueCoefficientBaseChange

open MixedOrbitRootFrobenius Polynomial
open scoped Polynomial

noncomputable section

variable {K F L L' : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [Algebra K F] [Field L] [Finite L] [Algebra K L] [Field L'] [Finite L'] [Algebra F L']
  {r : ℕ}

private theorem label_apply {k l : Type*} [Field k] [Fintype k] [Field l] [Finite l] [Algebra k l]
    (h : Module.finrank k l = r+1) (j : Fin (r+1)) (x : l) :
    frobeniusLabelsOfRank k l h j x = x ^ (Fintype.card k ^ j.val) := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic k l ^ j.val) x = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- Embedding an old coefficient carries its jth conjugate to the jth
conjugate over the new base field when the base degree preserves the generator. -/
theorem numberedLabel_map (f : L →+* L') (hr : Module.finrank K L = r+1)
    (hr' : Module.finrank F L' = r+1) (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K L])
    (j : Fin (r+1)) (x : L) :
    f (frobeniusLabelsOfRank K L hr j x) = frobeniusLabelsOfRank F L' hr' j (f x) := by
  let S := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hS : S ^ Module.finrank K F = S ^ 1 := pow_eq_pow_iff_modEq.mpr (by
    simpa only [S, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using hN)
  rw [pow_one] at hS
  have hret : (S ^ j.val) x = (S ^ (Module.finrank K F * j.val)) x := by
    rw [pow_mul, hS]
  simp only [S, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hret
  rw [label_apply, label_apply, Module.card_eq_pow_finrank (K := K) (V := F), ← pow_mul]
  exact (congrArg f hret).trans (map_pow f _ _)

omit [Fintype K] [Fintype F] [Finite L] in
/-- If the degree is one modulo the rank of the fixed constants E, it
is also one modulo every residue degree embedded in E. -/
theorem residue_modEq_of_constants (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) :
    Module.finrank K F ≡ 1 [MOD Module.finrank K L] :=
  hN.of_dvd ⟨Module.finrank L E, (Module.finrank_mul_finrank K L E).symm⟩

section Compatible

variable {E Ω : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Field Ω] [Algebra E Ω] [Algebra L' Ω] [Algebra L L']

/-- Compare the two images in a common field Ω. The old residue field maps
through E or through its base change L', with equal images of old coefficients. -/
theorem numberedLabel_common
    (hcomp : ∀ x : L, algebraMap E Ω (algebraMap L E x) = algebraMap L' Ω (algebraMap L L' x))
    (hr : Module.finrank K L = r+1) (hr' : Module.finrank F L' = r+1)
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) (j : Fin (r+1)) (x : L) :
    algebraMap E Ω (algebraMap L E (frobeniusLabelsOfRank K L hr j x)) =
      algebraMap L' Ω (frobeniusLabelsOfRank F L' hr' j (algebraMap L L' x)) := by
  rw [hcomp, numberedLabel_map (algebraMap L L') hr hr' (residue_modEq_of_constants E hN)]

/-- Coefficientwise equality of the old and new conjugate factors in Ω[X]. -/
theorem map_numbered_factor_common
    (hcomp : ∀ x : L, algebraMap E Ω (algebraMap L E x) = algebraMap L' Ω (algebraMap L L' x))
    (hr : Module.finrank K L = r+1) (hr' : Module.finrank F L' = r+1)
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) (j : Fin (r+1)) (Q : L[X]) :
    ((Q.map (frobeniusLabelsOfRank K L hr j).toRingHom).map (algebraMap L E)).map (algebraMap E Ω) =
      ((Q.map (algebraMap L L')).map (frobeniusLabelsOfRank F L' hr' j).toRingHom).map (algebraMap L' Ω) := by
  ext n
  simp only [coeff_map]
  exact numberedLabel_common hcomp hr hr' hN j (Q.coeff n)

end Compatible
end
end HereditaryAtomicity.PrimeCounterexample.MixedResidueCoefficientBaseChange
