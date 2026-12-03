import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Projecting with the Euler derivation

A normalized K-linear derivation kills the nonconstant Laurent residues under
the operator 1 − δ^(p−1). Its valuation loss follows explicitly from any
uniform bound for δ. This supplies the per-step estimate for complementary boundary factors.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def eulerDigitFilter (D : Derivation K E E) (p : ℕ) : E →ₗ[K] E :=
  LinearMap.id - D.toLinearMap ^ (p - 1)

/-- Laurent monomials are eigenvectors of the normalized derivation. -/
theorem eulerDerivation_zpow (D : Derivation K E E) (B : E)
    (hB : B ≠ 0) (hD : D B = B) (a : ℤ) :
    D (B ^ a) = (a : K) • B ^ a := by
  rw [D.leibniz_zpow, hD]
  have hp : B ^ (a - 1) * B = B ^ a := by
    calc B ^ (a - 1) * B = B ^ (a - 1) * B ^ (1 : ℤ) := by rw [zpow_one]
         _ = B ^ a := by rw [← zpow_add₀ hB, sub_add_cancel]
  rw [smul_eq_mul, hp, Int.cast_smul_eq_zsmul K]

private theorem iterate_eigenvalue (T : E →ₗ[K] E) (x : E) (c : K)
    (h : T x = c • x) (m : ℕ) : (T ^ m) x = c ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

/-- The single-coordinate Euler projector annihilates the n-th Laurent
monomial if and only if n has a nonzero residue modulo p. -/
theorem eulerDigitFilter_zpow (D : Derivation K E E) (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : E) (hB : B ≠ 0) (hD : D B = B) (t : K) (a : ℤ) :
    eulerDigitFilter D p (t • B ^ a) =
      if (p : ℤ) ∣ a then t • B ^ a else 0 := by
  change t • B ^ a - (D.toLinearMap ^ (p-1)) (t • B ^ a) = _
  rw [map_smul, iterate_eigenvalue D.toLinearMap _ (a : K) (eulerDerivation_zpow D B hB hD a)]
  by_cases ha : (p : ℤ) ∣ a
  · have hprim := (Fact.out : p.Prime).one_lt
    simp [ha, (CharP.intCast_eq_zero_iff K p a).mpr ha, zero_pow (by omega : p - 1 ≠ 0)]
  · have hZ : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    let f := ZMod.castHom (dvd_refl p) K
    have h1 : (a : K) ^ (p-1) = 1 := by
      simpa [f] using congrArg f (ZMod.pow_card_sub_one_eq_one hZ)
    simp [ha, h1]

/-- A multiplicative valuation bound for the derivation gives the per-step
bound for the Euler projector without any assumption on the value group rank. -/
theorem eulerDigitFilter_valuation_le (D : Derivation K E E) (p : ℕ)
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) (C : Γ) (hC : 1 ≤ C)
    (hD : ∀ x : E, v (D x) ≤ C * v x) (x : E) :
    v (eulerDigitFilter D p x) ≤ C ^ (p - 1) * v x := by
  have hit (m : ℕ) : v ((D.toLinearMap ^ m) x) ≤ C ^ m * v x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
      exact (hD _).trans (by grw [ih])
  apply v.map_sub_le _ (hit _)
  exact le_mul_of_one_le_left' (one_le_pow₀ hC)

end HereditaryAtomicity.AffinePerfection
