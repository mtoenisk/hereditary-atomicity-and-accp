import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
import HereditaryAtomicity.PrimeCounterexample.MixedHermiteDescent
import HereditaryAtomicity.PrimeCounterexample.MixedThreeParameters

/-! # Two contacts on the common generic constant-translation line -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial IntermediateField
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A single value of the translated constant coefficient cannot give two
distinct contact coordinates, even when they come from different graphs. -/
theorem eq_of_two_nonpole_contacts {b : Fin 3 → L} (hb : AlgebraicIndependent k b)
    (c a z : L) (U D V E : k[X]) (ha : aeval a D ≠ 0) (hz : aeval z E ≠ 0) :
    let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
    let Qa := U.map (algebraMap k L) + D.map (algebraMap k L)*W
    let Qz := V.map (algebraMap k L) + E.map (algebraMap k L)*W
    Qa.eval a = 0 → Qa.derivative.eval a = 0 → Qz.eval z = 0 → Qz.derivative.eval z = 0 →
      a = z := by
  let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
  dsimp only
  intro h₀ h₁ g₀ g₁
  by_contra haz
  let S := adjoin k {a,z}
  have haS : a ∈ S := subset_adjoin k _ (by simp)
  have hzS : z ∈ S := subset_adjoin k _ (by simp)
  obtain ⟨h,h'⟩ := tangent_jets_mem S U D W a haS ha h₀ h₁
  obtain ⟨g,g'⟩ := tangent_jets_mem S V E W z hzS hz g₀ g₁
  obtain ⟨_,hb₀,hb₁,hb₂⟩ := MixedHermiteDescent.cubic_coefficients_mem S haS hzS haz h h' g g'
  obtain ⟨i,hi⟩ := MixedThreeParameters.exists_not_mem_adjoin_pair hb a z
  fin_cases i
  · exact hi hb₀
  · exact hi hb₁
  · exact hi hb₂


/-- At a contact of a generic cubic the coordinate is transcendental over the
coefficient field of the graph. This excludes every fixed graph intersection
as a possible point of tangency on the common line. -/
theorem transcendental_of_nonpole_contact {b : Fin 3 → L} (hb : AlgebraicIndependent k b)
    (c a : L) (U D : k[X]) (ha : aeval a D ≠ 0) :
    let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
    let Q := U.map (algebraMap k L) + D.map (algebraMap k L)*W
    Q.eval a = 0 → Q.derivative.eval a = 0 → Transcendental k a := by
  let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
  dsimp only
  intro h h' halg
  let S := adjoin k ({a} ∪ {b 1,b 2})
  have haS : a ∈ S := subset_adjoin k _ (by simp)
  have h1 : b 1 ∈ S := subset_adjoin k _ (by simp)
  have h2 : b 2 ∈ S := subset_adjoin k _ (by simp)
  have hj := (tangent_jets_mem S U D W a haS ha h h').2
  have he : W.derivative.eval a = b 0 + 2*(b 1)*a + 3*(b 2)*a^2 := by
    simp only [W, MixedOrdinary.cubic, derivative_add, derivative_C, derivative_C_mul_X,
      derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
    ring
  have h0 : b 0 ∈ S := by
    have heq : b 0 = W.derivative.eval a - ((2*(b 1))*a + (3*(b 2))*a^2) := by rw [he]; ring
    rw [heq]
    exact S.sub_mem hj (S.add_mem (S.mul_mem (S.mul_mem (S.natCast_mem 2) h1) haS)
      (S.mul_mem (S.mul_mem (S.natCast_mem 3) h2) (S.toSubalgebra.pow_mem haS 2)))
  obtain ⟨i,hi⟩ := MixedThreeParameters.exists_not_mem_adjoin_algebraic_and_pair hb a (b 1) (b 2) halg
  fin_cases i
  · exact hi h0
  · exact hi h1
  · exact hi h2

/-- A tangent sheet cannot pass through a different rational graph at the
same coordinate if their cross product is nonzero. -/
theorem no_coincident_graph_at_contact {b : Fin 3 → L} (hb : AlgebraicIndependent k b)
    (c a : L) (U D V E : k[X]) (ha : aeval a D ≠ 0) (hsep : U*E - V*D ≠ 0) :
    let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
    let Q := U.map (algebraMap k L) + D.map (algebraMap k L)*W
    Q.eval a = 0 → Q.derivative.eval a = 0 →
      (V.map (algebraMap k L) + E.map (algebraMap k L)*W).eval a ≠ 0 := by
  let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
  dsimp only
  intro h h' hv
  have ht := transcendental_of_nonpole_contact hb c a U D ha h h'
  refine ht ⟨U*E-V*D,hsep,?_⟩
  simp only [eval_add,eval_mul,eval_map] at h hv
  change aeval a U + aeval a D * W.eval a = 0 at h
  change aeval a V + aeval a E * W.eval a = 0 at hv
  simp only [map_sub,map_mul]
  linear_combination aeval a E * h - aeval a D * hv

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
