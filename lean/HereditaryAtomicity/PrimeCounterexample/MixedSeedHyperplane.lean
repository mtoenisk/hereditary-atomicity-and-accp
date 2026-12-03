import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

/-! # Size of a seed hyperplane in any finite faithful normal cover -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

open MixedDivisorDegree
open scoped nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]

/-- In every finite cover, the size of a nonzero seed polynomial is its total degree times eight. -/
theorem size_seed_polynomial (f : Seed ι k) (hf : f ≠ 0) :
    size (ι := ι) (k := k) B (algebraMap (Seed ι k) B f) = 8 * f.totalDegree := by
  let S := Seed ι k
  let K := FractionRing S
  let L := FractionRing B
  let : FiniteDimensional K L := .of_isLocalization S B S⁰
  have hn : Algebra.intNorm S B (algebraMap S B f) =
      f ^ Module.finrank K L := by
    apply IsFractionRing.injective S K
    rw [Algebra.algebraMap_intNorm_fractionRing, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S K L, Algebra.norm_algebraMap, map_pow]
  have hd : (Module.finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have hp (n : ℕ) : (f^n).totalDegree = n * f.totalDegree := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hf) hf,
        ih, Nat.succ_mul]
  change 8 * ((Algebra.intNorm S B _).totalDegree : ℝ) / (Module.finrank K L : ℝ) = _
  rw [hn, hp, Nat.cast_mul]
  apply (div_eq_iff hd).mpr
  ring

/-- Every coordinate hyperplane has size eight, in the common seed normalization. -/
theorem size_seed_coordinate (j : ι) :
    size (ι := ι) (k := k) B (algebraMap (Seed ι k) B (MvPolynomial.X j)) = 8 := by
  simpa only [MvPolynomial.totalDegree_X, Nat.cast_one, mul_one] using
    size_seed_polynomial (ι := ι) (k := k) B (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)

end HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize
