import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic digit projections in purely inseparable extensions

For an element of exact Frobenius depth d over K, its first p^d powers
are independent. A linear functional extracting their constant coordinate
therefore extends over the ambient field. The last theorem identifies the
relative exponent for two literal root levels in a common overfield.
-/

namespace HereditaryAtomicity.AffinePerfection

section Digits

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Extend coefficient extraction on the first n independent powers to a
linear functional on all of E, even when those powers do not span E. -/
theorem exists_constant_coefficient_of_independent_powers
    (B : E) (n : ℕ) (hn : 0 < n) (h : LinearIndependent K (fun i : Fin n => B ^ i.val)) :
    ∃ P : E →ₗ[K] K, ∀ i : Fin n, P (B ^ i.val) = if i.val = 0 then 1 else 0 := by
  classical
  let f := Finsupp.linearCombination K (fun i : Fin n => B ^ i.val)
  let z : Fin n := ⟨0, hn⟩
  let P := (Finsupp.lapply z : (Fin n →₀ K) →ₗ[K] K).comp f.leftInverse
  refine ⟨P, fun i => ?_⟩
  have hi : f (Finsupp.single i 1) = B ^ i.val := by simp [f]
  rw [← hi, LinearMap.comp_apply, f.leftInverse_apply_of_inj (linearIndependent_iff_ker.mp h)]
  simp [Finsupp.single_apply, z, Fin.ext_iff]

/-- For the actual element exponent of a purely inseparable extension, the
required independent family has precisely p^d terms. -/
theorem exists_frobenius_digit_functional
    [IsPurelyInseparable K E] (p : ℕ) [ExpChar K p] (B : E) :
    ∃ P : E →ₗ[K] K, ∀ i : Fin (p ^ IsPurelyInseparable.elemExponent K B),
      P (B ^ i.val) = if i.val = 0 then 1 else 0 := by
  apply exists_constant_coefficient_of_independent_powers B _ (expChar_pow_pos K p _)
  have H := linearIndependent_pow (K := K) B
  rw [IsPurelyInseparable.minpoly_natDegree_eq' K p B] at H
  exact H

/-- A linear functional that extracts the constant digit from a positive power basis
annihilates every Laurent monomial outside the divisible exponents, even with a
coefficient in the previous field. -/
theorem project_zpow_of_power_digits {K E : Type*} [Field K] [Field E] [Algebra K E]
    (P : E →ₗ[K] K) {B : E} (hB : B ≠ 0) {n : ℕ} (hn : 0 < n) {c : K}
    (hc : B ^ n = algebraMap K E c)
    (h : ∀ i : Fin n, P (B ^ i.val) = if i.val = 0 then 1 else 0)
    (t : K) (a : ℤ) :
    algebraMap K E (P (t • B ^ a)) = if (n : ℤ) ∣ a then t • B ^ a else 0 := by
  have hn' : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  let i : Fin n := ⟨(a % n).toNat, by
    exact Int.toNat_lt (Int.emod_nonneg a hn'.ne') |>.mpr (Int.emod_lt_of_pos a hn')⟩
  have hi : (i.val : ℤ) = a % n := Int.toNat_of_nonneg (Int.emod_nonneg a hn'.ne')
  have hdecomp : B ^ a = (c ^ (a / n)) • B ^ i.val := by
    calc
      B ^ a = B ^ ((n : ℤ) * (a / n) + i.val) := by rw [hi, Int.mul_ediv_add_emod]
      _ = (c ^ (a / n)) • B ^ i.val := by
        rw [zpow_add₀ hB, zpow_mul, zpow_natCast, zpow_natCast, hc, Algebra.smul_def, map_zpow₀]
  have hz : i.val = 0 ↔ (n : ℤ) ∣ a := by
    rw [Int.dvd_iff_emod_eq_zero, ← hi, Nat.cast_eq_zero]
  rw [hdecomp, P.map_smul, P.map_smul, h i]
  by_cases hd : (n : ℤ) ∣ a
  · simp [hd, hz.mpr hd, Algebra.smul_def]
  · simp [hd, mt hz.mp hd]

/-- In a purely inseparable field tower, one projection fixes the previous
field and extracts precisely the Laurent monomials with exponent divisible by
the degree of the chosen generator over it. -/
theorem exists_frobenius_digit_projection
    [IsPurelyInseparable K E] (p : ℕ) [ExpChar K p] (B : E) (hB : B ≠ 0) :
    ∃ P : E →ₗ[K] K, (∀ t : K, P (algebraMap K E t) = t) ∧
      ∀ (t : K) (a : ℤ), algebraMap K E (P (t • B ^ a)) =
        if (p : ℤ) ^ IsPurelyInseparable.elemExponent K B ∣ a then t • B ^ a else 0 := by
  obtain ⟨P, hP⟩ := exists_frobenius_digit_functional (K := K) p B
  have hn := expChar_pow_pos K p (IsPurelyInseparable.elemExponent K B)
  have hone : P 1 = 1 := by simpa using hP ⟨0, hn⟩
  refine ⟨P, ?_, fun t a => ?_⟩
  · intro t
    have h := P.map_smul t (1 : E)
    simpa [Algebra.smul_def, hone] using h
  · simpa only [Nat.cast_pow] using project_zpow_of_power_digits P hB hn
      (IsPurelyInseparable.algebraMap_elemReduct_eq' K p B).symm hP t a

end Digits

section RootLevels

variable {Ω : Type*} [Field Ω] (K : Subfield Ω) (p : ℕ) [ExpChar Ω p]

/-- The elements of the common overfield whose p^d powers belong to K. -/
def frobeniusLevel (d : ℕ) : Subfield Ω :=
  K.comap (iterateFrobenius Ω p d)

theorem mem_frobeniusLevel {x : Ω} {d : ℕ} :
    x ∈ frobeniusLevel K p d ↔ x ^ p ^ d ∈ K := Iff.rfl

theorem frobeniusLevel_mono : Monotone (frobeniusLevel K p) := by
  intro i j hij x hx
  change x ^ p ^ j ∈ K
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, pow_mul]
  exact K.pow_mem hx _

/-- Membership in the previous level of a power reads off its absolute depth. -/
theorem pow_mem_frobeniusLevel_iff {x : Ω} {e l : ℕ} :
    x ^ p ^ e ∈ frobeniusLevel K p l ↔ x ∈ frobeniusLevel K p (e + l) := by
  simp only [mem_frobeniusLevel, pow_add, pow_mul]

/-- The scalar action for two nested levels is determined by their inclusion. -/
@[instance_reducible]
def frobeniusLevelAlgebra {l d : ℕ} (hld : l ≤ d) :
    Algebra (frobeniusLevel K p l) (frobeniusLevel K p d) :=
  (Subfield.inclusion (frobeniusLevel_mono K p hld)).toAlgebra

theorem pow_mem_level_range_iff {l d : ℕ} (hld : l ≤ d) (b : frobeniusLevel K p d) (e : ℕ) :
    let := frobeniusLevelAlgebra K p hld
    b ^ p ^ e ∈ (algebraMap (frobeniusLevel K p l) (frobeniusLevel K p d)).range ↔
      (b : Ω) ∈ frobeniusLevel K p (e + l) := by
  let := frobeniusLevelAlgebra K p hld
  rw [← pow_mem_frobeniusLevel_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h : (c : Ω) = (b : Ω) ^ p ^ e := congrArg Subtype.val hc
    exact h ▸ c.property
  · intro h
    exact ⟨⟨_, h⟩, rfl⟩

/-- Every element of the upper level returns to the lower one after d−l steps. -/
theorem isPurelyInseparable_frobeniusLevel {l d : ℕ} (hld : l ≤ d) :
    let := frobeniusLevelAlgebra K p hld
    IsPurelyInseparable (frobeniusLevel K p l) (frobeniusLevel K p d) := by
  let := frobeniusLevelAlgebra K p hld
  apply (isPurelyInseparable_iff_pow_mem _ p).mpr
  intro x
  refine ⟨d - l, (pow_mem_level_range_iff K p hld x (d - l)).mpr ?_⟩
  simpa only [Nat.sub_add_cancel hld] using x.property

/-- For an element first occurring at level d, the element exponent over
level l is exactly d−l. This includes both the initial level and l=d. -/
theorem elemExponent_frobeniusLevel {l d : ℕ} (hld : l ≤ d) (b : frobeniusLevel K p d)
    (hfirst : ∀ e < d, (b : Ω) ∉ frobeniusLevel K p e) :
    let := frobeniusLevelAlgebra K p hld
    let := isPurelyInseparable_frobeniusLevel K p hld
    IsPurelyInseparable.elemExponent (frobeniusLevel K p l) b = d - l := by
  let := frobeniusLevelAlgebra K p hld
  let := isPurelyInseparable_frobeniusLevel K p hld
  apply le_antisymm
  · apply IsPurelyInseparable.elemExponent_le_of_pow_mem' p
    apply (pow_mem_level_range_iff K p hld b (d - l)).mpr
    simpa only [Nat.sub_add_cancel hld] using b.property
  · by_contra! h
    have hm := (pow_mem_level_range_iff K p hld b _).mp
      (IsPurelyInseparable.elemExponent_def' (frobeniusLevel K p l) p b)
    exact hfirst _ (by omega) hm

/-- The algebraic digit filter across an arbitrary gap between root levels.
One projection handles all integer exponents and all lower-field coefficients. -/
theorem exists_frobeniusLevel_digit_projection {l d : ℕ} (hld : l ≤ d)
    (B : frobeniusLevel K p d) (hB : B ≠ 0)
    (hfirst : ∀ e < d, (B : Ω) ∉ frobeniusLevel K p e) :
    let := frobeniusLevelAlgebra K p hld
    ∃ P : (frobeniusLevel K p d) →ₗ[frobeniusLevel K p l] (frobeniusLevel K p l),
      (∀ t : frobeniusLevel K p l, P (algebraMap _ _ t) = t) ∧
      ∀ (t : frobeniusLevel K p l) (a : ℤ),
        algebraMap (frobeniusLevel K p l) (frobeniusLevel K p d) (P (t • B ^ a)) =
          if (p : ℤ) ^ (d - l) ∣ a then t • B ^ a else 0 := by
  let := frobeniusLevelAlgebra K p hld
  let := isPurelyInseparable_frobeniusLevel K p hld
  simpa only [elemExponent_frobeniusLevel K p hld B hfirst] using
    exists_frobenius_digit_projection (K := frobeniusLevel K p l) p B hB

end RootLevels

end HereditaryAtomicity.AffinePerfection
