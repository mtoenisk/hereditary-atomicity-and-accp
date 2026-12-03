import HereditaryAtomicity.PrimeCounterexample.MixedGenericSection
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Critical points for one common generic constant-translation line

The three nonconstant coefficients of a cubic are fixed, but algebraically
independent. For every graph of the form U(X)/X^r, the derivative numerator
on this one line has a root away from zero, also in characteristics two and
three. The argument records two nonvanishing coefficients before base change.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L]

/-- A split polynomial with two nonzero coefficients has a nonzero root. -/
theorem exists_nonzero_root {P : L[X]} (hP : P.Splits) {i j : ℕ} (hij : i ≠ j)
    (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) :
    ∃ y : L, y ≠ 0 ∧ P.eval y = 0 := by
  classical
  by_contra! h
  have hrep := Multiset.eq_replicate_of_mem (s := P.roots) (a := (0:L)) (by
    intro z hz
    by_contra hz'
    exact h z hz' (mem_roots'.mp hz).2)
  have he := hP.eq_prod_roots
  rw [hrep] at he
  simp only [Multiset.map_replicate, map_zero, sub_zero, Multiset.prod_replicate] at he
  have hi' := congrArg (fun p : L[X] => p.coeff i) he
  have hj' := congrArg (fun p : L[X] => p.coeff j) he
  simp only [coeff_C_mul_X_pow] at hi' hj'
  split at hi' <;> split at hj' <;> grind

/-- The cubic contribution to the derivative numerator, added to an arbitrary
fixed part T. The factor X^r is the graph denominator. -/
def genericCritical (T : k[X]) (r : ℕ) : (MvPolynomial (Fin 3) k)[X] :=
  T.map MvPolynomial.C +
    C (MvPolynomial.X 0) * X ^ (2*r) +
    C (MvPolynomial.C (2:k) * MvPolynomial.X 1) * X ^ (2*r+1) +
    C (MvPolynomial.C (3:k) * MvPolynomial.X 2) * X ^ (2*r+2)

private theorem affine_ne (a b : k) (hb : b ≠ 0) (i : Fin 3) :
    MvPolynomial.C a + MvPolynomial.C b * (MvPolynomial.X i : MvPolynomial (Fin 3) k) ≠ 0 := by
  intro he
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0:k))) he
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1:k))) he
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero,
    mul_zero, add_zero, mul_one] at h0 h1
  exact hb (by simpa [h0] using h1)

/-- The same three generic coefficients give a non-pole critical coordinate
for every member of any finite collection of rational graphs. -/
theorem exists_generic_critical [IsAlgClosed L] (φ : MvPolynomial (Fin 3) k →+* L)
    (hφ : Function.Injective φ) (T : k[X]) (r : ℕ) :
    ∃ y : L, y ≠ 0 ∧ ((genericCritical T r).map φ).eval y = 0 := by
  have h₀ : (genericCritical T r).coeff (2*r) ≠ 0 := by
    simp only [genericCritical,coeff_add,coeff_C_mul_X_pow,coeff_map]
    simpa using
      affine_ne (T.coeff (2*r)) (1:k) one_ne_zero (0:Fin 3)
  have h₁ {i : ℕ} (h : (genericCritical T r).coeff i ≠ 0) :
      ((genericCritical T r).map φ).coeff i ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff φ hφ).mpr h
  by_cases htwo : (2:k) = 0
  · have hthree : (3:k) ≠ 0 := by
      have he : (3:k) = 2+1 := by norm_num
      simp [he,htwo]
    apply exists_nonzero_root (IsAlgClosed.splits _) (i := 2*r) (j := 2*r+2)
      (by omega) (h₁ h₀) (h₁ ?_)
    simp only [genericCritical,coeff_add,coeff_C_mul_X_pow,coeff_map]
    simpa using
      affine_ne (T.coeff (2*r+2)) (3:k) hthree (2:Fin 3)
  · apply exists_nonzero_root (IsAlgClosed.splits _) (i := 2*r) (j := 2*r+1)
      (by omega) (h₁ h₀) (h₁ ?_)
    simp only [genericCritical,coeff_add,coeff_C_mul_X_pow,coeff_map]
    simpa using
      affine_ne (T.coeff (2*r+1)) (2:k) htwo (1:Fin 3)


/-- At a root the derivative numerator of the rational graph is the
ordinary derivative of the translated section multiplied by its denominator. -/
theorem derivative_at_root (U D W : L[X]) (c a : L)
    (h : (U + D * (C c + W)).eval a = 0) :
    (D * U.derivative - U * D.derivative + D^2 * W.derivative).eval a =
      D.eval a * (U + D * (C c + W)).derivative.eval a := by
  simp only [eval_add, eval_mul, eval_C] at h
  simp only [derivative_add, derivative_mul, derivative_C, zero_add, eval_add,
    eval_mul, eval_sub, eval_pow, eval_C]
  linear_combination -D.derivative.eval a * h

/-- Every graph on the common generic line has a ramified fibre away from
the pole. Only the constant coefficient and critical point vary with U and r. -/
theorem exists_generic_branch [IsAlgClosed L] (φ : MvPolynomial (Fin 3) k →+* L)
    (hφ : Function.Injective φ) (U : k[X]) (r : ℕ) :
    let ψ := φ.comp MvPolynomial.C
    let W := MixedOrdinary.cubic 0 (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
      (φ (MvPolynomial.X 2))
    ∃ a c : L, a ≠ 0 ∧ (U.map ψ + X^r * (C c + W)).eval a = 0 ∧
      (U.map ψ + X^r * (C c + W)).derivative.eval a = 0 := by
  let ψ := φ.comp MvPolynomial.C
  let W := MixedOrdinary.cubic 0 (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
    (φ (MvPolynomial.X 2))
  let D := (X:L[X])^r
  let T := (X^r: k[X]) * U.derivative - U*(X^r).derivative
  obtain ⟨a,ha,hcrit⟩ := exists_generic_critical φ hφ T r
  have hp : D.eval a ≠ 0 := by simpa [D] using pow_ne_zero r ha
  let c := -(U.map ψ).eval a / D.eval a - W.eval a
  have hRoot : (U.map ψ + D*(C c + W)).eval a = 0 := by
    simp only [eval_add,eval_mul,eval_C,c,sub_add_cancel]
    rw [mul_comm (D.eval a), div_mul_cancel₀ _ hp, add_neg_cancel]
  refine ⟨a,c,ha,hRoot,?_⟩
  have hpoly : (genericCritical T r).map φ =
      D * (U.map ψ).derivative - U.map ψ * D.derivative + D^2 * W.derivative := by
    have hder : ((X^r:k[X]).derivative).map ψ = (X^r:L[X]).derivative := by
      rw [← derivative_map]
      simp
    simp [genericCritical,T,D,W,MixedOrdinary.cubic,Polynomial.map_map,
      derivative_map,ψ,pow_add,pow_mul,hder,map_ofNat]
    ring
  rw [hpoly, derivative_at_root _ _ _ _ _ hRoot] at hcrit
  exact (mul_eq_zero.mp hcrit).resolve_left hp


/-- The value and slope of a tangent section at a non-pole belong to the
subfield generated by the contact coordinate and the graph coefficients. -/
theorem tangent_jets_mem [Algebra k L] (S : IntermediateField k L) (U D : k[X])
    (W : L[X]) (a : L) (hmem : a ∈ S) (ha : aeval a D ≠ 0)
    (h : (U.map (algebraMap k L) + D.map (algebraMap k L)*W).eval a = 0)
    (h' : (U.map (algebraMap k L) + D.map (algebraMap k L)*W).derivative.eval a = 0) :
    W.eval a ∈ S ∧ W.derivative.eval a ∈ S := by
  have hev (P : k[X]) : aeval a P ∈ S := by
    let x : S := ⟨a,hmem⟩
    have hx : algebraMap S L (aeval x P) ∈ S := (aeval x P).property
    rw [← aeval_algebraMap_apply] at hx
    exact hx
  simp only [eval_add,eval_mul,eval_map] at h
  change aeval a U + aeval a D * W.eval a = 0 at h
  have hv : W.eval a ∈ S := by
    have eq : W.eval a = -aeval a U / aeval a D := by
      apply (eq_div_iff ha).mpr
      linear_combination h
    rw [eq]
    exact S.div_mem (S.neg_mem (hev U)) (hev D)
  refine ⟨hv,?_⟩
  simp only [derivative_add,derivative_mul,derivative_map,eval_add,eval_mul,eval_map] at h'
  change aeval a U.derivative + (aeval a D.derivative * W.eval a + aeval a D * W.derivative.eval a) = 0 at h'
  have eq : W.derivative.eval a = -(aeval a U.derivative + aeval a D.derivative * W.eval a) / aeval a D := by
    apply (eq_div_iff ha).mpr
    linear_combination h'
  rw [eq]
  exact S.div_mem (S.neg_mem (S.add_mem (hev _) (S.mul_mem (hev _) hv))) (hev _)

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
