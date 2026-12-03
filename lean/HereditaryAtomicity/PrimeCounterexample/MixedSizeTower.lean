import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

/-!
# Normalized mixed-stage size under finite tower operations
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedSizeTower

open MixedDivisorDegree MixedPrincipalSize
open scoped nonZeroDivisors

noncomputable section
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k]
variable (B C : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra (Seed ι k) B]
    [Algebra B C] [Algebra (Seed ι k) C] [IsScalarTower (Seed ι k) B C]
    [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Module.Finite B C] [FaithfulSMul B C]
    [Module.Finite (Seed ι k) C] [FaithfulSMul (Seed ι k) C]

local notation "S" => Seed ι k
local notation "K₀" => FractionRing S
local notation "K₁" => FractionRing B
local notation "K₂" => FractionRing C

/-- Taking a relative norm multiplies normalized size by the relative degree. -/
theorem size_relative_norm (z : C) :
    size (ι := ι) (k := k) B (Algebra.intNorm B C z) =
      Module.finrank K₁ K₂ * size (ι := ι) (k := k) C z := by
  have : FiniteDimensional K₀ K₁ := .of_isLocalization S B S⁰
  have : FiniteDimensional K₁ K₂ := .of_isLocalization B C B⁰
  have h₁ : (Module.finrank K₀ K₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := K₀) (M := K₁)).ne'
  have h₂ : (Module.finrank K₁ K₂ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := K₁) (M := K₂)).ne'
  unfold size
  rw [Algebra.intNorm_intNorm, ← Module.finrank_mul_finrank K₀ K₁ K₂, Nat.cast_mul]
  field_simp

/-- Inclusion in a finite successor preserves every old element's size. -/
theorem size_algebraMap (z : B) (hz : z ≠ 0) :
    size (ι := ι) (k := k) C (algebraMap B C z) = size (ι := ι) (k := k) B z := by
  have : FiniteDimensional K₀ K₁ := .of_isLocalization S B S⁰
  have : FiniteDimensional K₁ K₂ := .of_isLocalization B C B⁰
  have hn : Algebra.intNorm B C (algebraMap B C z) = z ^ Module.finrank K₁ K₂ := by
    apply IsFractionRing.injective B K₁
    rw [Algebra.algebraMap_intNorm_fractionRing, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply B K₁ K₂, Algebra.norm_algebraMap, map_pow]
  have hpos : (0 : ℝ) < Module.finrank K₁ K₂ := by exact_mod_cast Module.finrank_pos (R := K₁) (M := K₂)
  apply (mul_left_cancel₀ hpos.ne' : ∀ {a b : ℝ}, ↑(Module.finrank K₁ K₂) * a = ↑(Module.finrank K₁ K₂) * b → a = b)
  rw [← size_relative_norm (ι := ι) (k := k) B C, hn]
  have hN := (Algebra.intNorm_ne_zero (A := S) (B := B)).mpr hz
  have hpow (n : ℕ) : ((Algebra.intNorm S B z)^n).totalDegree =
      n * (Algebra.intNorm S B z).totalDegree := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hN) hN,
          ih, Nat.succ_mul]
  unfold size
  rw [map_pow, hpow, Nat.cast_mul]
  ring

end
end HereditaryAtomicity.PrimeCounterexample.MixedSizeTower
