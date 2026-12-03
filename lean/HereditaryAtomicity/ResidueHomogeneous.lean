import HereditaryAtomicity.SparseProductCut
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Homogeneous forms with no residue zero

These are literal binary homogeneous polynomial evaluations. A rootless residue
polynomial gives a form whose valuation is the degree times the smaller input
order. All nonzero and intrinsic-unit assertions are explicit.
-/

noncomputable section
namespace HereditaryAtomicity

open Polynomial
open scoped NNReal

/-- Evaluation of the degree-`n` binary homogenization of a polynomial. -/
def binaryHomogeneousEval {R : Type*} [CommSemiring R]
    (p : R[X]) (n : ℕ) (a b : R) : R :=
  ∑ j ∈ Finset.range (n+1), p.coeff j * a^j * b^(n-j)

theorem map_binaryHomogeneousEval {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : R[X]) (n : ℕ) (a b : R) :
    f (binaryHomogeneousEval p n a b) =
      binaryHomogeneousEval (p.map f) n (f a) (f b) := by
  simp [binaryHomogeneousEval, map_sum, map_mul, map_pow]

theorem binaryHomogeneousEval_scale {R : Type*} [CommSemiring R]
    (p : R[X]) (n : ℕ) (a b t : R) :
    binaryHomogeneousEval p n (a*t) (b*t) =
      binaryHomogeneousEval p n a b * t^n := by
  simp only [binaryHomogeneousEval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow, mul_pow]
  calc
    p.coeff j * (a^j*t^j) * (b^(n-j)*t^(n-j)) =
        (p.coeff j * a^j * b^(n-j)) * (t^j*t^(n-j)) := by ring
    _ = (p.coeff j * a^j * b^(n-j)) * t^n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]

theorem binaryHomogeneousEval_one {R : Type*} [CommSemiring R]
    (p : R[X]) (n : ℕ) (hn : p.natDegree ≤ n) (a : R) :
    binaryHomogeneousEval p n a 1 = p.eval a := by
  simp only [binaryHomogeneousEval, one_pow, mul_one]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn) a).symm

theorem binaryHomogeneousEval_zero {R : Type*} [CommSemiring R]
    (p : R[X]) (n : ℕ) (a : R) :
    binaryHomogeneousEval p n a 0 = p.coeff n * a^n := by
  classical
  rw [binaryHomogeneousEval, Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    have hpos : 0 < n-j := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjn)
    simp [zero_pow (Nat.ne_of_gt hpos)]
  · simp

theorem binaryHomogeneousEval_div {k : Type*} [Field k]
    (p : k[X]) (n : ℕ) (hn : p.natDegree ≤ n) (a b : k) (hb : b ≠ 0) :
    binaryHomogeneousEval p n a b = p.eval (a/b) * b^n := by
  simpa [hb, binaryHomogeneousEval_one p n hn] using
    binaryHomogeneousEval_scale p n (a/b) 1 b

/-- A monic rootless polynomial homogenizes to a binary form with no nontrivial zero. -/
theorem binaryHomogeneousEval_ne_zero {k : Type*} [Field k]
    (p : k[X]) (n : ℕ) (hn : p.natDegree = n) (hp : p.Monic)
    (hroot : ∀ z : k, p.eval z ≠ 0) {a b : k} (hab : a ≠ 0 ∨ b ≠ 0) :
    binaryHomogeneousEval p n a b ≠ 0 := by
  by_cases hb : b = 0
  · subst b
    rw [binaryHomogeneousEval_zero, ← hn, hp.coeff_natDegree, one_mul]
    exact pow_ne_zero _ (hab.resolve_right (not_ne_iff.mpr rfl))
  · rw [binaryHomogeneousEval_div p n hn.le a b hb]
    exact mul_ne_zero (hroot _) (pow_ne_zero _ hb)

/-- The residue form is a unit whenever one residue coordinate is nonzero. -/
theorem binaryHomogeneousEval_isUnit {V : Type*} [CommRing V] [IsLocalRing V]
    (p : V[X]) (n : ℕ)
    (hres : ∀ x y : IsLocalRing.ResidueField V, x ≠ 0 ∨ y ≠ 0 →
      binaryHomogeneousEval (p.map (IsLocalRing.residue V)) n x y ≠ 0)
    (a b : V) (hab : IsUnit a ∨ IsUnit b) :
    IsUnit (binaryHomogeneousEval p n a b) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_binaryHomogeneousEval]
  apply hres
  exact hab.imp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr)

/-- An anisotropic residue form has exactly the expected valuation at every
pair of nonzero elements of the valuation ring. -/
theorem realValuationOrder_binaryHomogeneousEval
    {K : Type*} [Field K] (W : ValuationSubring K) (v : Valuation K ℝ≥0)
    (hw : ∀ x : K, x ∈ W ↔ v x ≤ 1) (p : W[X]) (n : ℕ)
    (hres : ∀ x y : IsLocalRing.ResidueField W, x ≠ 0 ∨ y ≠ 0 →
      binaryHomogeneousEval (p.map (IsLocalRing.residue W)) n x y ≠ 0)
    (a b : W) (ha : a ≠ 0) (hb : b ≠ 0) :
    binaryHomogeneousEval p n a b ≠ 0 ∧
      realValuationOrder v (binaryHomogeneousEval p n a b : W) =
        n * min (realValuationOrder v a) (realValuationOrder v b) := by
  have haK : (a : K) ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have hbK : (b : K) ≠ 0 := Subtype.coe_ne_coe.mpr hb
  obtain ⟨t, ht0, hat, hbt, hcoord, htprof⟩ : ∃ t : K, t ≠ 0 ∧
      v a ≤ v t ∧ v b ≤ v t ∧ ((a : K)/t = 1 ∨ (b : K)/t = 1) ∧
      realValuationOrder v t = min (realValuationOrder v a) (realValuationOrder v b) := by
    rcases le_total (v a) (v b) with h | h
    · exact ⟨b, hbK, h, le_rfl, Or.inr (div_self hbK),
        (min_eq_right ((realValuationOrder_le_iff v hbK haK).mpr h)).symm⟩
    · exact ⟨a, haK, le_rfl, h, Or.inl (div_self haK),
        (min_eq_left ((realValuationOrder_le_iff v haK hbK).mpr h)).symm⟩
  have htval : 0 < v t := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ht0)
  let aa : W := ⟨(a:K)/t, (hw _).mpr (by
    rw [map_div₀]; exact (div_le_one htval).mpr hat)⟩
  let bb : W := ⟨(b:K)/t, (hw _).mpr (by
    rw [map_div₀]; exact (div_le_one htval).mpr hbt)⟩
  have hunitcoord : IsUnit aa ∨ IsUnit bb := by
    rcases hcoord with h | h
    · left
      have heq : aa = 1 := Subtype.ext h
      rw [heq]; exact isUnit_one
    · right
      have heq : bb = 1 := Subtype.ext h
      rw [heq]; exact isUnit_one
  let z : W := binaryHomogeneousEval p n aa bb
  have hz : IsUnit z := binaryHomogeneousEval_isUnit p n hres aa bb hunitcoord
  have hz0 : (z : K) ≠ 0 := Subtype.coe_ne_coe.mpr hz.ne_zero
  have hzprof : realValuationOrder v z = 0 :=
    realValuationOrder_eq_zero_of_isUnit v W.toSubring (fun x hx =>
      (realValuationOrder_nonneg_iff v (Subtype.coe_ne_coe.mpr hx)).mpr
        ((hw x).mp x.property)) hz
  have hscale : ((binaryHomogeneousEval p n a b : W) : K) = (z : K)*t^n := by
    have h := binaryHomogeneousEval_scale (p.map W.subtype) n
      ((a:K)/t) ((b:K)/t) t
    change W.subtype (binaryHomogeneousEval p n a b) =
      W.subtype (binaryHomogeneousEval p n aa bb) * t^n
    rw [map_binaryHomogeneousEval, map_binaryHomogeneousEval]
    simpa only [div_mul_cancel₀ _ ht0, aa, bb, ValuationSubring.coe_subtype] using h
  have hne : binaryHomogeneousEval p n a b ≠ 0 := by
    intro heq
    have hzero : (z : K)*t^n = 0 := by simpa only [heq, ZeroMemClass.coe_zero] using hscale.symm
    exact mul_ne_zero hz0 (pow_ne_zero _ ht0) hzero
  refine ⟨hne, ?_⟩
  rw [hscale, realValuationOrder_mul v hz0 (pow_ne_zero _ ht0),
    hzprof, realValuationOrder_pow, zero_add, htprof]

/-- Positive-degree homogeneous forms preserve every ideal containing both inputs. -/
theorem binaryHomogeneousEval_mem_ideal {R : Type*} [CommRing R]
    (p : R[X]) (n : ℕ) (hn : 0 < n) (I : Ideal R) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : binaryHomogeneousEval p n a b ∈ I := by
  apply I.sum_mem
  intro j _
  by_cases hj : j = 0
  · subst j
    simpa only [pow_zero, mul_one, Nat.sub_zero] using
      I.mul_mem_left (p.coeff 0) (I.pow_mem_of_mem hb n hn)
  · exact I.mul_mem_right _ (I.mul_mem_left _ (I.pow_mem_of_mem ha j (Nat.pos_of_ne_zero hj)))

end HereditaryAtomicity
