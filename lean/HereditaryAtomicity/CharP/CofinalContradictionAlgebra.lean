import HereditaryAtomicity.CharP.ZeroGapAtomic
import HereditaryAtomicity.CharP.CofinalLogUnit
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Algebra for the cofinal-component contradiction

These identities use actual source factors and an actual derivation of the
constructed subring. A common-stage factorization returns every logarithmic
derivative to the chosen maximal stalk. A unit of the constructed subring has
logarithmic derivative in the fixed source principal ideal.
-/

open scoped BigOperators

namespace HereditaryAtomicity.CharP.Cofinal

section Field
variable {K : Type*} [Field K]

/-- The first identity for the third cofinal component condition, with multiplicities represented by
the finite index type. Pairwise-product identities are not needed. -/
theorem scaled_log_eq_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a da r : ι → K) (q t : K) (p : ℕ) (i : ι)
    (ha : a i ≠ 0) (hprod : ∏ j, a j = q ^ p * t) (hda : da i = t * r i) :
    q ^ p * (da i / a i) = r i * ∏ j ∈ Finset.univ.erase i, a j := by
  rw [← mul_div_assoc]
  apply (div_eq_iff ha).mpr
  rw [hda]
  have he := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  rw [hprod] at he
  linear_combination -r i * he

end Field

section Subring
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (S : Subring R)

/-- If all derivatives lie in yR, the logarithmic derivative of an intrinsic
subring unit lies in yR too: its inverse is still a source element. -/
theorem unit_log_mem_source_principal (δ : S → K) (y : R)
    (hδ : ∀ a : S, ∃ r : R, δ a = algebraMap R K (y * r))
    (a : S) (ha : IsUnit a) :
    ∃ r : R, δ a / algebraMap S K a = algebraMap R K (y * r) := by
  rcases ha with ⟨u, rfl⟩
  obtain ⟨r, hr⟩ := hδ (u : S)
  refine ⟨r * (((u⁻¹ : Sˣ) : S) : R), ?_⟩
  rw [hr, div_eq_mul_inv, map_mul, map_mul, map_mul, mul_assoc]
  congr 1
  congr 1
  change (algebraMap S K (u : S))⁻¹ = algebraMap S K ((u⁻¹ : Sˣ) : S)
  exact (map_units_inv (algebraMap S K) u).symm

end Subring

section LogConstant
variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- Dividing out a nonzero derivation-constant factor preserves the actual
logarithmic derivative. -/
theorem log_mul_constant (δ : Derivation ℤ A K) (f w : A)
    (hf : δ f = 0) (hf0 : algebraMap A K f ≠ 0) :
    δ (f * w) / algebraMap A K (f * w) = δ w / algebraMap A K w := by
  rw [δ.leibniz, hf, smul_zero, add_zero, map_mul, Algebra.smul_def]
  exact mul_div_mul_left _ _ hf0

end LogConstant

section Source
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Clearing a denominator outside Q witnesses membership in the actual
localization inside the specified fraction field. -/
theorem mem_maximalStalk_of_scaled_return (Q : MaximalSpectrum R)
    (q r : R) (p : ℕ) (z : K) (hq : q ∉ Q.asIdeal)
    (he : algebraMap R K (q ^ p) * z = algebraMap R K r) :
    z ∈ maximalStalk R K Q := by
  have hqp : q ^ p ∉ Q.asIdeal := fun h =>
    hq ((inferInstance : Q.asIdeal.IsPrime).mem_of_pow_mem p h)
  have hq0 : algebraMap R K (q ^ p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      (fun h => hqp (h ▸ Q.asIdeal.zero_mem))
  refine ⟨r, q ^ p, hqp, ?_⟩
  rw [← he, mul_assoc, mul_comm z, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]

end Source

section Factorization
universe u
variable {R : Type u} [CommRing R]

/-- An atomic factorization of one specified element gives an exact finite
product, retaining its association unit as one additional factor. -/
theorem exists_exact_factorization_of_hasAtomicFactorization {z : R}
    (hz : Factorization.HasAtomicFactorization z) :
    ∃ (ι : Type u) (_ : Fintype ι) (s : ι → R),
      (∏ i, s i) = z ∧ ∀ i, IsUnit (s i) ∨ Irreducible (s i) := by
  classical
  obtain ⟨s, hs, u, hu⟩ := hz
  let t : Multiset R := (u : R) ::ₘ s
  refine ⟨t, inferInstance, fun i => (i : R), ?_, ?_⟩
  · rw [← Multiset.prod_eq_prod_coe]
    simpa only [t, Multiset.prod_cons, mul_comm] using hu
  · intro i
    rcases Multiset.mem_cons.mp (Multiset.coe_mem (x := i)) with hi | hi
    · apply Or.inl
      change IsUnit (i : R)
      rw [hi]
      exact u.isUnit
    · exact Or.inr (hs _ hi)

end Factorization

end HereditaryAtomicity.CharP.Cofinal
