import Mathlib.FieldTheory.LinearDisjoint

/-!
# Residue degrees after later constant extensions

The ordinary-cover construction reserves the prime divisors of a finite splitting field's degree before
choosing later constant extensions. Coprimality implies linear disjointness at
each finite step. A linear relation over the union uses only finitely many
coefficients, so the reserved field remains linearly disjoint from the union.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open IntermediateField Module

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A finite reserved extension is linearly disjoint from the entire increasing
union of future constant fields whenever their finite-stage degrees are coprime. -/
theorem linearDisjoint_future_constants (R : IntermediateField k Ω) [FiniteDimensional k R]
    (C : ℕ → IntermediateField k Ω) (hC : Monotone C)
    (hcop : ∀ n, (finrank k R).Coprime (finrank k (C n))) :
    R.LinearDisjoint ↥(⨆ n, C n) := by
  classical
  let b := Module.finBasis k R
  apply IntermediateField.LinearDisjoint.of_basis_left b
  rw [Fintype.linearIndependent_iff]
  intro coeff hzero i
  have hstage (j) : ∃ n, ((coeff j : ↥(⨆ n, C n)) : Ω) ∈ C n := by
    have hj := (coeff j).property
    rwa [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hC.directed_le,
      Set.mem_iUnion] at hj
  choose stage hstage using hstage
  let N := Finset.univ.sup stage
  let oldCoeff (j) : C N := ⟨coeff j, hC (Finset.le_sup (Finset.mem_univ j)) (hstage j)⟩
  have hold : R.LinearDisjoint (C N) := IntermediateField.LinearDisjoint.of_finrank_coprime (hcop N)
  have hi := Fintype.linearIndependent_iff.mp (hold.linearIndependent_left b.linearIndependent)
    oldCoeff (by exact hzero) i
  exact Subtype.ext (congrArg ((↑) : C N → Ω) hi)

/-- The degree of a reserved field over the full future constants remains its
original degree. -/
theorem finrank_adjoin_future_constants (R : IntermediateField k Ω) [FiniteDimensional k R]
    (C : ℕ → IntermediateField k Ω) (hC : Monotone C)
    (hcop : ∀ n, (finrank k R).Coprime (finrank k (C n))) :
    finrank (⨆ n, C n : IntermediateField k Ω)
      (adjoin (⨆ n, C n : IntermediateField k Ω) (R : Set Ω)) = finrank k R := by
  have h := linearDisjoint_future_constants R C hC hcop
  exact congrArg Cardinal.toNat h.adjoin_rank_eq_rank_left_of_isAlgebraic_left

/-- Relative degree for two embedded fields with a specified inclusion. -/
noncomputable def relativeDegree {A B : IntermediateField k Ω} (hab : A ≤ B) : ℕ :=
  finrank A (extendScalars hab)

private theorem mul_relativeDegree {A B : IntermediateField k Ω} (hab : A ≤ B) :
    finrank k A * relativeDegree hab = finrank k B := by
  exact Module.finrank_mul_finrank k A (extendScalars hab)

/-- Excluding the prime divisors of a reserved degree at each individual adjunction
gives the coprimality required of the accumulated finite constant fields. -/
theorem coprime_of_future_prime_degrees (d : ℕ) (C : ℕ → IntermediateField k Ω)
    (hC : Monotone C) (hbase : C 0 = ⊥)
    (hstep : ∀ n, let e := relativeDegree (hC (Nat.le_succ n))
      e.Prime ∧ ¬ e ∣ d) :
    ∀ n, d.Coprime (finrank k (C n)) := by
  intro n
  induction n with
  | zero =>
    have e := congrArg (fun A : IntermediateField k Ω ↦ finrank k A) hbase
    exact e.trans IntermediateField.finrank_bot ▸ Nat.coprime_one_right d
  | succ n ih =>
    obtain ⟨hp, hnd⟩ := hstep n
    rw [← mul_relativeDegree (hC (Nat.le_succ n))]
    exact ih.mul_right (hp.coprime_iff_not_dvd.mpr hnd).symm

/-- For any nested pair of protected residue fields inside the reserved field, the
relative degree is unchanged after adjoining *all* future constants. Apply to
the fields of a protected label and a nonzero lift, and again with the common
coordinate field adjoined, to preserve both degree conclusions for the ordinary cover. -/
theorem relativeDegree_adjoin_future_constants
    {A B R : IntermediateField k Ω} [FiniteDimensional k R] (hab : A ≤ B) (hbr : B ≤ R)
    (C : ℕ → IntermediateField k Ω) (hC : Monotone C)
    (hcop : ∀ n, (finrank k R).Coprime (finrank k (C n))) :
    let K := ⨆ n, C n
    relativeDegree (adjoin.mono K (A : Set Ω) (B : Set Ω) hab) = relativeDegree hab := by
  let K := ⨆ n, C n
  have hdeg (U : IntermediateField k Ω) (hu : U ≤ R) :
      finrank K (adjoin K (U : Set Ω)) = finrank k U := by
    have : FiniteDimensional k U := FiniteDimensional.of_injective
      (IntermediateField.inclusion hu).toLinearMap (IntermediateField.inclusion hu).injective
    exact finrank_adjoin_future_constants U C hC fun n ↦
      (hcop n).coprime_dvd_left (finrank_dvd_of_le_right hu)
  have ha := hdeg A (hab.trans hbr)
  have hb := hdeg B hbr
  have : FiniteDimensional k A := FiniteDimensional.of_injective
    (IntermediateField.inclusion (hab.trans hbr)).toLinearMap
    (IntermediateField.inclusion (hab.trans hbr)).injective
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := k) (M := A))
  calc
    _ = finrank K (adjoin K (B : Set Ω)) := by
      rw [← ha]
      exact mul_relativeDegree (adjoin.mono K (A : Set Ω) (B : Set Ω) hab)
    _ = finrank k B := hb
    _ = _ := (mul_relativeDegree hab).symm

end HereditaryAtomicity.CharTwoCounterexample
