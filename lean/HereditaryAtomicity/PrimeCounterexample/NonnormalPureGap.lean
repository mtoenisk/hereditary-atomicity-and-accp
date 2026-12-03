import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower
import HereditaryAtomicity.CharTwoCounterexample.SmallDivisor
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Contraction and the pole gap of a weighted pure affine step -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial IntermediateField WithZero

variable {K : Type*} [Field K] (A : Subring K)

private theorem bounded_degree_representation {U a : K} {Q : ℕ} (hQ : 0 < Q)
    (ha : a ∈ A) (hp : U ^ Q = a) {x : K} (hx : x ∈ Algebra.adjoin A {U}) :
    ∃ g : A[X], g.natDegree < Q ∧ aeval U g = x := by
  obtain ⟨f,hf⟩ := Algebra.adjoin_mem_exists_aeval A U hx
  let G : A[X] := X ^ Q - C ⟨a,ha⟩
  have hd : G.natDegree = Q := natDegree_X_pow_sub_C
  have hn : G ≠ 1 := fun h => hQ.ne' (hd.symm.trans (by rw [h]; exact natDegree_one))
  have hz : aeval U G = 0 := by
    simp only [G, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hp
  exact ⟨f %ₘ G, hd ▸ natDegree_modByMonic_lt f (monic_X_pow_sub_C _ hQ.ne') hn,
    (aeval_modByMonic_eq_self_of_root hz).trans hf⟩

/-- Distinct pole classes of the power basis force every genuinely new affine
element to have at least the pole of the adjoined coordinate. -/
theorem adjoin_pole_gap_of_power_mem {U : K} {Q : ℕ} (hQ : 0 < Q)
    (hU : U ≠ 0) (hpow : U ^ Q ∈ A) (v : Valuation K ℤᵐ⁰) (old : A → ℤ)
    (hold : ∀ a : A, a ≠ 0 → (v (a : K)).log = old a * Q)
    (hnonneg : ∀ a : A, a ≠ 0 → 0 ≤ old a)
    (hunit : IsUnit ((v U).log : ZMod Q)) (hpos : 0 ≤ (v U).log)
    {x : K} (hx : x ∈ Algebra.adjoin A {U}) (hnew : x ∉ A) :
    (v U).log ≤ (v x).log := by
  obtain ⟨g,hd,hg⟩ := bounded_degree_representation A hQ hpow rfl hx
  have hgpos : 0 < g.natDegree := by
    by_contra! hh
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [he, aeval_C] at hg
    exact hnew (hg ▸ (g.coeff 0).property)
  have hlead := natDegree_mem_support_of_nonzero (ne_zero_of_natDegree_gt hgpos)
  have hterm := CharTwoCounterexample.term_pole_le_eval_pole A.subtype Subtype.val_injective v
    U hU Q old hold hunit g hd hlead
  change old (g.coeff g.natDegree) * Q + g.natDegree * (v U).log ≤ (v (aeval U g)).log at hterm
  rw [hg] at hterm
  have hco := mul_nonneg (hnonneg _ (mem_support_iff.mp hlead)) (Int.natCast_nonneg Q)
  have hdegree : (1 : ℤ) ≤ g.natDegree := by exact_mod_cast hgpos
  linarith [mul_le_mul_of_nonneg_right hdegree hpos]

/-- For `U=b*u` with `u^Q=w`, a primitive old pole order of `w` makes
the new power-basis classes distinct. The weighted affine generator gives
the explicit lower bound `Q * old(b) + old(w)`. -/
theorem weighted_root_pole_gap {Q : ℕ} (hQ : 0 < Q) (b w : A) (hb : b ≠ 0)
    (hw : w ≠ 0) (u : K) (hu : u ^ Q = (w : K)) (v : Valuation K ℤᵐ⁰) (old : A → ℤ)
    (hold : ∀ a : A, a ≠ 0 → (v (a : K)).log = old a * Q)
    (hnonneg : ∀ a : A, a ≠ 0 → 0 ≤ old a) (hprim : IsUnit (old w : ZMod Q))
    {x : K} (hx : x ∈ Algebra.adjoin A {(b : K) * u}) (hnew : x ∉ A) :
    old b * Q + old w ≤ (v x).log := by
  have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
  have hwK : (w : K) ≠ 0 := fun h => hw (Subtype.ext h)
  have huK : u ≠ 0 := by rintro rfl; exact hwK (hu.symm.trans (zero_pow hQ.ne'))
  have hlogs := congrArg (fun z : K => (v z).log) hu
  simp only [map_pow, WithZero.log_pow, Int.nsmul_eq_mul, hold w hw] at hlogs
  have huval : (v u).log = old w := by
    apply mul_left_cancel₀ (by exact_mod_cast hQ.ne' : (Q : ℤ) ≠ 0)
    simpa only [mul_comm (old w)] using hlogs
  have hweight : (v ((b : K) * u)).log = old b * Q + old w := by
    rw [v.map_mul, WithZero.log_mul (v.ne_zero_iff.mpr hbK) (v.ne_zero_iff.mpr huK), hold b hb, huval]
  have hpow : ((b : K) * u)^Q ∈ A := by
    rw [mul_pow,hu]
    exact A.mul_mem (A.pow_mem b.property _) w.property
  rw [← hweight]
  apply adjoin_pole_gap_of_power_mem A hQ (mul_ne_zero hbK huK) hpow v old hold hnonneg _ _ hx hnew
  · simpa only [hweight, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_add] using hprim
  · rw [hweight]
    exact add_nonneg (mul_nonneg (hnonneg b hb) (Int.natCast_nonneg _)) (hnonneg w hw)

/-- The same degree-sized affine power basis proves contraction into the
original order, without requiring that the old order be normal. -/
theorem adjoin_power_contracts (F : Subfield K) (hAF : (A : Set K) ⊆ F)
    {Q : ℕ} (hQ : 0 < Q) {U : K} (hpow : U ^ Q ∈ A)
    (hdeg : (minpoly F U).natDegree = Q) {x : K}
    (hx : x ∈ Algebra.adjoin A {U}) (hF : x ∈ F) : x ∈ A := by
  obtain ⟨g,hg,gx⟩ := bounded_degree_representation A hQ hpow rfl hx
  let i : A →+* F := A.subtype.codRestrict F (fun a => hAF a.property)
  let y : F := ⟨x,hF⟩
  let q : F[X] := g.map i - C y
  have hqdeg : q.natDegree < Q := (natDegree_sub_le _ _).trans_lt (max_lt
    (natDegree_map_le.trans_lt hg) (by simpa only [natDegree_C] using hQ))
  have hy : aeval U (g.map i) = x := by
    rw [aeval_def, eval₂_map]
    exact gx
  have he : aeval U q = 0 := by simp only [q, map_sub, aeval_C, hy]; exact sub_self x
  have hz : q = 0 := by
    by_contra hne
    exact hqdeg.not_ge (hdeg ▸ natDegree_le_of_dvd (minpoly.dvd F U he) hne)
  have hpoly : g.map i = C y := sub_eq_zero.mp hz
  have hc := congrArg (fun t : F[X] => t.coeff 0) hpoly
  simp only [coeff_map, coeff_C_zero] at hc
  have hx' : (g.coeff 0 : K) = x := congrArg Subtype.val hc
  exact hx' ▸ (g.coeff 0).property

/-- Multiplying the primitive root by a nonzero old coefficient leaves the
field degree unchanged. Consequently the weighted order contracts to the
old order inside its old field. -/
theorem weighted_root_contracts (F : Subfield K) (hAF : (A : Set K) ⊆ F)
    {Q : ℕ} (hQ : 0 < Q) (b w : A) (hb : b ≠ 0) (u : K) (hu : u ^ Q = (w : K))
    (hdeg : Module.finrank F F⟮u⟯ = Q) {x : K}
    (hx : x ∈ Algebra.adjoin A {(b : K) * u}) (hF : x ∈ F) : x ∈ A := by
  let b₀ : F := ⟨b,hAF b.property⟩
  let w₀ : F := ⟨w,hAF w.property⟩
  have hb₀ : b₀ ≠ 0 := fun h => hb (Subtype.ext (congrArg (fun t : F => (t : K)) h))
  have hpow : ((b : K) * u)^Q = algebraMap F K (b₀ ^ Q * w₀) := by
    rw [mul_pow,hu,map_mul,map_pow]
    rfl
  have hint : IsIntegral F ((b : K) * u) := IsIntegral.of_pow hQ (hpow ▸ isIntegral_algebraMap)
  have heq : F⟮(b : K) * u⟯ = F⟮u⟯ := by
    rw [mul_comm]
    exact IntermediateField.adjoin_simple_mul_algebraMap (F := F) u b₀ hb₀
  apply adjoin_power_contracts A F hAF hQ (U := (b : K) * u) _ _ hx hF
  · rw [mul_pow,hu]
    exact A.mul_mem (A.pow_mem b.property _) w.property
  · rw [← IntermediateField.adjoin.finrank hint,heq,hdeg]

end HereditaryAtomicity.PrimeCounterexample
