import HereditaryAtomicity.PrimeCounterexample.MixedThreeParameters
import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
import Mathlib.Algebra.Polynomial.HasseDeriv

/-! # Excluding triple contact on the generic translation line -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial IntermediateField
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private theorem hasse_two_mul (F G : L[X]) :
    hasseDeriv 2 (F*G) = F*hasseDeriv 2 G + F.derivative*G.derivative + hasseDeriv 2 F*G := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem cubic_second (s b d e a : L) :
    (hasseDeriv 2 (MixedOrdinary.cubic s b d e)).eval a = d + 3*e*a := by
  have hb : C b * X = monomial 1 b := by simp [← C_mul_X_pow_eq_monomial]
  simp only [MixedOrdinary.cubic, hb, C_mul_X_pow_eq_monomial, map_add,
    hasseDeriv_C 2 s (by decide), hasseDeriv_monomial, eval_add, eval_zero, eval_monomial]
  norm_num [Nat.choose]

private theorem cubic_first (s b d e a : L) :
    (MixedOrdinary.cubic s b d e).derivative.eval a = b + 2*d*a + 3*e*a^2 := by
  simp only [MixedOrdinary.cubic, derivative_add, derivative_C, derivative_C_mul_X,
    derivative_C_mul_X_pow, eval_add, eval_zero, eval_mul, eval_C, eval_X, eval_pow]
  norm_num
  ring

/-- At a non-pole of the graph, a contact with zero first derivative has
nonzero second Hasse derivative, in every characteristic. -/
theorem hasse_two_ne_zero_of_contact {b : Fin 3 → L} (hb : AlgebraicIndependent k b)
    (c a : L) (U D : k[X]) (ha : aeval a D ≠ 0) :
    let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
    let Q := U.map (algebraMap k L) + D.map (algebraMap k L)*W
    Q.eval a = 0 → Q.derivative.eval a = 0 → (hasseDeriv 2 Q).eval a ≠ 0 := by
  dsimp only
  intro h h' h₂
  let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
  let S := adjoin k {a,b 2}
  have hA : a ∈ S := subset_adjoin k _ (by simp)
  have hB : b 2 ∈ S := subset_adjoin k _ (by simp)
  obtain ⟨hW,hW'⟩ := tangent_jets_mem S U D W a hA ha h h'
  have hev (P : k[X]) : aeval a P ∈ S := by
    let x : S := ⟨a,hA⟩
    have hx : algebraMap S L (aeval x P) ∈ S := (aeval x P).property
    rw [← aeval_algebraMap_apply] at hx
    exact hx
  simp only [map_add, hasse_two_mul, hasseDeriv_map, derivative_map, eval_add, eval_mul, eval_map] at h₂
  change aeval a (hasseDeriv 2 U) + (aeval a D * (hasseDeriv 2 W).eval a +
    aeval a D.derivative * W.derivative.eval a + aeval a (hasseDeriv 2 D)*W.eval a) = 0 at h₂
  have heq : (hasseDeriv 2 W).eval a = -(aeval a (hasseDeriv 2 U) +
      aeval a D.derivative * W.derivative.eval a + aeval a (hasseDeriv 2 D)*W.eval a) / aeval a D := by
    apply (eq_div_iff ha).mpr
    linear_combination h₂
  have hH : (hasseDeriv 2 W).eval a ∈ S := by
    rw [heq]
    exact S.div_mem (S.neg_mem (S.add_mem (S.add_mem (hev _) (S.mul_mem (hev _) hW'))
      (S.mul_mem (hev _) hW))) (hev _)
  dsimp only [W] at hH
  rw [cubic_second] at hH
  have h₁ : b 1 ∈ S := by
    have hz := S.sub_mem hH (S.mul_mem (S.mul_mem (S.natCast_mem 3) hB) hA)
    simpa only [Nat.cast_ofNat, add_sub_cancel_right] using hz
  dsimp only [W] at hW'
  rw [cubic_first] at hW'
  have h₀ : b 0 ∈ S := by
    have hz := S.sub_mem (S.sub_mem hW'
      (S.mul_mem (S.mul_mem (S.natCast_mem 3) hB) (S.toSubalgebra.pow_mem hA 2)))
      (S.mul_mem (S.mul_mem (S.natCast_mem 2) h₁) hA)
    simpa only [Nat.cast_ofNat, add_sub_cancel_right] using hz
  obtain ⟨i,hi⟩ := MixedThreeParameters.exists_not_mem_adjoin_pair hb a (b 2)
  fin_cases i
  · exact hi h₀
  · exact hi h₁
  · exact hi hB

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
