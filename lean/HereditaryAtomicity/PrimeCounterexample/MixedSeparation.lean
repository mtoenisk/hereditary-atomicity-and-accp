import HereditaryAtomicity.CharTwoCounterexample.BlockComparison
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Separation of protected point evaluations by mixed weighted blocks

In weighted separation the last ratio in a block can differ by a scalar of degree at
most its weight. Two consecutive fixed slots determine this scalar in every
characteristic. All of the old-stage generators then have the same values.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedSeparation

open Polynomial
open scoped Polynomial IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The graph below the leading term, before multiplication by X^m. The low
polynomial includes the cubic and the transverse constant −L(u)^N. -/
noncomputable def taggedPart (slots : Finset ℕ) (value : ℕ → K) (low : K[X]) : K[X] :=
  X ^ 5 + X ^ 6 + (∑ j ∈ slots, C (value j) * X ^ j) + low

/-- The full ratio equation is X^M plus this tail. The final constant is
the evaluation of the old endpoint raised to m. -/
noncomputable def ratioTail (m : ℕ) (slots : Finset ℕ) (value : ℕ → K) (low : K[X])
    (endpointTerm : K) : K[X] :=
  X ^ m * taggedPart slots value low + C endpointTerm

private theorem taggedPart_coeff (slots : Finset ℕ) (value : ℕ → K) {low : K[X]}
    (hdeg : low.natDegree ≤ 3) {i : ℕ} (hi : 3 < i) :
    (taggedPart slots value low).coeff i =
      (if i = 5 then 1 else 0) + (if i = 6 then 1 else 0) +
        (if i ∈ slots then value i else 0) := by
  classical
  have hz := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi)
  simp [taggedPart, coeff_add, coeff_X_pow, finsetSum_coeff, hz]

theorem ratioTail_coeff (m : ℕ) (slots : Finset ℕ) (value : ℕ → K) {low : K[X]}
    (hdeg : low.natDegree ≤ 3) (endpointTerm : K) {i : ℕ} (hi : 3 < i) :
    (ratioTail m slots value low endpointTerm).coeff (m + i) =
      (if i = 5 then 1 else 0) + (if i = 6 then 1 else 0) +
        (if i ∈ slots then value i else 0) := by
  rw [ratioTail, coeff_add, Nat.add_comm m i, coeff_X_pow_mul, coeff_C]
  simp [show i ≠ 0 by omega, taggedPart_coeff slots value hdeg hi]

theorem ratioTail_degree_le {m H : ℕ} (slots : Finset ℕ) (value : ℕ → K) {low : K[X]}
    (hdeg : low.natDegree ≤ 3) (hH : 6 ≤ H) (hslots : ∀ j ∈ slots, j ≤ H)
    (endpointTerm : K) : (ratioTail m slots value low endpointTerm).natDegree ≤ m + H := by
  have hpart : (taggedPart slots value low).natDegree ≤ H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hnot : i ∉ slots := fun h => hi.not_ge (hslots i h)
    rw [taggedPart_coeff slots value hdeg (by omega)]
    simp [hnot, show i ≠ 5 by omega, show i ≠ 6 by omega]
  unfold ratioTail
  apply natDegree_add_le_of_degree_le _ (by simp)
  exact natDegree_mul_le.trans (Nat.add_le_add (by simp) hpart)

/-- In the field containing the scale, equality of two consecutive fixed
coefficients forces scale one directly, without a separability assumption. -/
private theorem recover_at_consecutive_slots {p q : K[X]} {t : E} {z : K} {M H j : ℕ}
    (hz : z ≠ 0) (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (hdeg : H < (minpoly K t).natDegree)
    (ht : t ^ M + aeval t p = 0)
    (hzt : (algebraMap K E z * t) ^ M + aeval (algebraMap K E z * t) q = 0)
    (hp₀ : p.coeff j = 1) (hq₀ : q.coeff j = 1)
    (hp₁ : p.coeff (j + 1) = 1) (hq₁ : q.coeff (j + 1) = 1) : z = 1 ∧ q = p := by
  have hid := CharTwoCounterexample.block_polynomial_identity hp hq hdeg ht hzt
  have hcoeff (i : ℕ) : q.coeff i * z ^ i = z ^ M * p.coeff i := by
    simpa only [comp_C_mul_X_coeff, coeff_C_mul] using congrArg (fun f : K[X] => f.coeff i) hid
  have h₀ : z ^ j = z ^ M := by simpa [hp₀, hq₀] using hcoeff j
  have h₁ : z ^ (j + 1) = z ^ M := by simpa [hp₁, hq₁] using hcoeff (j + 1)
  have hone : z = 1 := mul_left_cancel₀ (pow_ne_zero j hz) (by
    simpa only [pow_succ, mul_one] using h₁.trans h₀.symm)
  exact ⟨hone, by ext i; simpa [hone] using hcoeff i⟩

/-- The weight may be divisible by the characteristic. The old multipliers
may differ, as happens with distinct embeddings of the scalar constants. -/
theorem recover_weighted_ratio {p q : K[X]} {t t' : E} {w w' : K} {d M H j : ℕ}
    (hd : 0 < d) (ht0 : t ≠ 0) (ht'0 : t' ≠ 0) (hw' : w' ≠ 0)
    (hblock : algebraMap K E w * t ^ d = algebraMap K E w' * t' ^ d)
    (hdeg : d * H < (minpoly K t).natDegree)
    (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (ht : t ^ M + aeval t p = 0) (ht' : t' ^ M + aeval t' q = 0)
    (hp₀ : p.coeff j = 1) (hq₀ : q.coeff j = 1)
    (hp₁ : p.coeff (j + 1) = 1) (hq₁ : q.coeff (j + 1) = 1) :
    t' = t ∧ q = p ∧ w' = w := by
  let z := t' / t
  have hpower : z ^ d = algebraMap K E (w / w') := by
    rw [show z = t' / t from rfl, div_pow, map_div₀,
      div_eq_div_iff (pow_ne_zero d ht0) (by simpa using hw')]
    simpa only [mul_comm] using hblock.symm
  let L := K⟮z⟯
  let zL : L := IntermediateField.AdjoinSimple.gen K z
  let ι := algebraMap K L
  have hz : zL ≠ 0 := fun h => (div_ne_zero ht'0 ht0) (congrArg ((↑) : L → E) h)
  have hzt : algebraMap L E zL * t = t' := div_mul_cancel₀ t' ht0
  have hdegree := CharTwoCounterexample.block_degree_after_adjoining_scale hd.ne' ⟨_, hpower⟩ hdeg
  obtain ⟨hz1, htail⟩ := recover_at_consecutive_slots (j := j) (p := p.map ι) (q := q.map ι) hz
    (natDegree_map_le.trans hp) (natDegree_map_le.trans hq) hdegree
    (by simpa only [ι, aeval_map_algebraMap] using ht)
    (by simpa only [hzt, ι, aeval_map_algebraMap] using ht')
    (by simp [hp₀]) (by simp [hq₀]) (by simp [hp₁]) (by simp [hq₁])
  have ht_eq : t' = t := by simpa only [hz1, map_one, one_mul] using hzt.symm
  refine ⟨ht_eq, Polynomial.map_injective ι ι.injective htail, (algebraMap K E).injective ?_⟩
  exact mul_right_cancel₀ (pow_ne_zero d ht0) (ht_eq ▸ hblock.symm)


/-- For the ordinary equation used for weighted separation, a nonzero common block value
identifies the last ratio and both maps on the entire old algebra. The cubic
and endpoint constants can have different evaluations. All old generators,
including generators for an extension of the prime field, occupy distinct
slots strictly above six. -/
theorem protected_points_agree {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Algebra R K] (φ ψ : A →ₐ[R] K) (slots : Finset ℕ) (a : ℕ → A)
    (hgen : Algebra.adjoin R (a '' (slots : Set ℕ)) = ⊤)
    {m M H i d : ℕ} (hH : 6 ≤ H) (htags : ∀ j ∈ slots, 6 < j ∧ j ≤ H)
    {g₁ g₂ : K[X]} (hg₁ : g₁.natDegree ≤ 3) (hg₂ : g₂.natDegree ≤ 3)
    (c₁ c₂ : K) {t t' : E} {w w' : K} (hd : 0 < d) (hdi : d ≤ i)
    (hnz : algebraMap K E w * t ^ d ≠ 0)
    (hblock : algebraMap K E w * t ^ d = algebraMap K E w' * t' ^ d)
    (hfield : i * (m + H) < (minpoly K t).natDegree)
    (h₁ : t ^ M + aeval t (ratioTail m slots (φ ∘ a) g₁ c₁) = 0)
    (h₂ : t' ^ M + aeval t' (ratioTail m slots (ψ ∘ a) g₂ c₂) = 0) :
    t' = t ∧ φ = ψ := by
  have hnz' : algebraMap K E w' * t' ^ d ≠ 0 := hblock ▸ hnz
  have ht : t ≠ 0 := by rintro rfl; simp [zero_pow hd.ne'] at hnz
  have ht' : t' ≠ 0 := by rintro rfl; simp [zero_pow hd.ne'] at hnz'
  have hw' : w' ≠ 0 := by rintro rfl; simp at hnz'
  have h5 : 5 ∉ slots := fun h => (by have := (htags 5 h).1; omega)
  have h6 : 6 ∉ slots := fun h => (lt_irrefl 6) (htags 6 h).1
  have markers (v : ℕ → K) (g : K[X]) (hg : g.natDegree ≤ 3) (c : K) :
      (ratioTail m slots v g c).coeff (m + 5) = 1 ∧
        (ratioTail m slots v g c).coeff (m + 6) = 1 := by
    constructor
    · simpa [h5] using ratioTail_coeff m slots v hg c (by decide : 3 < 5)
    · simpa [h6] using ratioTail_coeff m slots v hg c (by decide : 3 < 6)
  have hm₁ := markers (φ ∘ a) g₁ hg₁ c₁
  have hm₂ := markers (ψ ∘ a) g₂ hg₂ c₂
  obtain ⟨ht_eq, htail, _⟩ := recover_weighted_ratio hd ht ht' hw' hblock
    ((Nat.mul_le_mul_right (m + H) hdi).trans_lt hfield)
    (ratioTail_degree_le slots _ hg₁ hH (fun j hj => (htags j hj).2) c₁)
    (ratioTail_degree_le slots _ hg₂ hH (fun j hj => (htags j hj).2) c₂)
    h₁ h₂ hm₁.1 hm₂.1 hm₁.2 hm₂.2
  refine ⟨ht_eq, AlgHom.ext_of_adjoin_eq_top hgen ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  have hjs : j ∈ slots := hj
  have hj6 := (htags j hjs).1
  have heq := congrArg (fun q : K[X] => q.coeff (m + j)) htail.symm
  rw [ratioTail_coeff _ _ _ hg₁ _ (by omega), ratioTail_coeff _ _ _ hg₂ _ (by omega)] at heq
  simpa [show j ≠ 5 by omega, show j ≠ 6 by omega, hjs] using heq

end HereditaryAtomicity.PrimeCounterexample.MixedSeparation
