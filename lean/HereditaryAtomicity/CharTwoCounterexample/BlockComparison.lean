import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Coefficient recovery from weighted blocks

In block comparison a generic embedding or a comparison of geometric points sends a last
coordinate `t` to `d * t`. The polynomials `p` and `q` below are the two
specializations of the terms below the leading monomial, including the old
endpoint with its sign. Their fixed fourth and eighth coefficients distinguish
the scale in characteristic two.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Polynomial
open scoped Polynomial IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The bound used for a weighted block survives adjoining its scale: a
scale whose `a`-th power is old costs at most a factor of `a` in degree.
This also covers even `a` and a purely inseparable scale. -/
theorem block_degree_after_adjoining_scale {t d : E} {a H : ℕ} (ha : a ≠ 0)
    (hpower : ∃ b : K, d ^ a = algebraMap K E b)
    (hdegree : a * H < (minpoly K t).natDegree) :
    H < (minpoly K⟮d⟯ t).natDegree := by
  obtain ⟨b, hb⟩ := hpower
  have hroot : aeval d (X ^ a - C b) = 0 := by simp [hb]
  have hd : IsIntegral K d := ⟨_, monic_X_pow_sub_C b ha, hroot⟩
  have hscale : Module.finrank K K⟮d⟯ ≤ a := by
    rw [IntermediateField.adjoin.finrank hd]
    simpa using natDegree_le_of_dvd (minpoly.dvd K d hroot) (monic_X_pow_sub_C b ha).ne_zero
  have ht : IsIntegral K t := by
    by_contra h
    simp [minpoly.eq_zero h] at hdegree
  let L := K⟮d⟯
  let T := L⟮t⟯
  have htL : IsIntegral L t := ht.tower_top
  let : Module.Finite K L := IntermediateField.adjoin.finiteDimensional hd
  let : Module.Finite L T := IntermediateField.adjoin.finiteDimensional htL
  let : Module.Finite K T := Module.Finite.trans L T
  let u : T := IntermediateField.AdjoinSimple.gen L t
  have hu : minpoly K t = minpoly K u :=
    minpoly.algHom_eq (T.val.restrictScalars K) T.val.injective u
  by_contra! hsmall
  apply (not_le_of_gt hdegree)
  calc
    (minpoly K t).natDegree = (minpoly K u).natDegree := congrArg natDegree hu
    _ ≤ Module.finrank K T := minpoly.natDegree_le u
    _ = Module.finrank K L * Module.finrank L T := (Module.finrank_mul_finrank K L T).symm
    _ ≤ a * H := Nat.mul_le_mul hscale ((IntermediateField.adjoin.finrank htL).le.trans hsmall)

/-- Comparing two degree-`M` coordinate equations at `t` and `d * t` cancels
the leading monomial. If the degree of `t` is larger than both remaining
degrees, the comparison is a polynomial identity over the coefficient field. -/
theorem block_polynomial_identity {p q : K[X]} {t : E} {d : K} {M H : ℕ}
    (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (hdegree : H < (minpoly K t).natDegree)
    (ht : t ^ M + aeval t p = 0)
    (hdt : (algebraMap K E d * t) ^ M + aeval (algebraMap K E d * t) q = 0) :
    q.comp (C d * X) = C (d ^ M) * p := by
  apply sub_eq_zero.mp
  by_contra hne
  have hroot : aeval t (q.comp (C d * X) - C (d ^ M) * p) = 0 := by
    simp only [map_sub, aeval_comp, map_mul, aeval_C, aeval_X, map_pow]
    rw [mul_pow] at hdt
    linear_combination hdt - (algebraMap K E d) ^ M * ht
  have hlower := natDegree_le_of_dvd (minpoly.dvd K t hroot) hne
  have hcomp : (q.comp (C d * X)).natDegree ≤ H := calc
    _ ≤ q.natDegree * (C d * X).natDegree := natDegree_comp_le
    _ ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ ≤ H := by simpa using hq
  have hupper := natDegree_sub_le (q.comp (C d * X)) (C (d ^ M) * p)
  exact (not_le_of_gt hdegree) (hlower.trans (hupper.trans
    (max_le hcomp ((natDegree_C_mul_le _ _).trans hp))))

/-- The fourth and eighth coefficients force the scale to be one and return
every encoded coefficient, including the coefficients of the old generators. -/
theorem block_recover_coefficients [CharP K 2] {p q : K[X]} {t : E} {d : K} {M H : ℕ}
    (hd : d ≠ 0) (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (hdegree : H < (minpoly K t).natDegree)
    (ht : t ^ M + aeval t p = 0)
    (hdt : (algebraMap K E d * t) ^ M + aeval (algebraMap K E d * t) q = 0)
    (hp4 : p.coeff 4 = 1) (hq4 : q.coeff 4 = 1)
    (hp8 : p.coeff 8 = 1) (hq8 : q.coeff 8 = 1) :
    d = 1 ∧ q = p := by
  have hid := block_polynomial_identity hp hq hdegree ht hdt
  have hcoeff (n : ℕ) : q.coeff n * d ^ n = d ^ M * p.coeff n := by
    simpa only [comp_C_mul_X_coeff, coeff_C_mul] using congrArg (fun f : K[X] => f.coeff n) hid
  have h4 : d ^ 4 = d ^ M := by simpa [hp4, hq4] using hcoeff 4
  have h8 : d ^ 8 = d ^ M := by simpa [hp8, hq8] using hcoeff 8
  have hfourth : d ^ 4 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hd)
    calc
      d ^ 4 * d ^ 4 = d ^ 8 := by ring
      _ = d ^ 4 * 1 := by rw [mul_one, h8, h4]
  have hone : d = 1 := by
    simpa using (ExpChar.pow_prime_pow_mul_eq_one_iff 2 2 1 d).mp hfourth
  exact ⟨hone, by ext n; simpa [hone] using hcoeff n⟩

/-- Generic and residue-field comparison for a weighted block. Its two old
nonzero factors may include different evaluations of the scalar and of all
earlier coordinates. Equality of the blocks recovers the last coordinate,
every coefficient of the two low polynomials, and the old weight. -/
theorem weighted_block_recovery [CharP K 2] {p q : K[X]} {t t' : E} {w w' : K} {a M H : ℕ}
    (ha : a ≠ 0) (ht0 : t ≠ 0) (ht'0 : t' ≠ 0) (hw' : w' ≠ 0)
    (hblock : algebraMap K E w * t ^ a = algebraMap K E w' * t' ^ a)
    (hdegree : a * H < (minpoly K t).natDegree)
    (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (ht : t ^ M + aeval t p = 0) (ht' : t' ^ M + aeval t' q = 0)
    (hp4 : p.coeff 4 = 1) (hq4 : q.coeff 4 = 1)
    (hp8 : p.coeff 8 = 1) (hq8 : q.coeff 8 = 1) :
    t' = t ∧ q = p ∧ w' = w := by
  let d := t' / t
  have hpower : d ^ a = algebraMap K E (w / w') := by
    rw [show d = t' / t from rfl, div_pow, map_div₀,
      div_eq_div_iff (pow_ne_zero a ht0) (by simpa using hw')]
    simpa only [mul_comm] using hblock.symm
  let L := K⟮d⟯
  let r : L := IntermediateField.AdjoinSimple.gen K d
  let : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hr : r ≠ 0 := by
    intro h
    exact (div_ne_zero ht'0 ht0) (congrArg ((↑) : L → E) h)
  have hrt : algebraMap L E r * t = t' := div_mul_cancel₀ t' ht0
  let ι := algebraMap K L
  have hdegreeL : H < (minpoly L t).natDegree :=
    block_degree_after_adjoining_scale ha ⟨_, hpower⟩ hdegree
  obtain ⟨hr1, heq⟩ := block_recover_coefficients (p := p.map ι) (q := q.map ι) hr
    (natDegree_map_le.trans hp) (natDegree_map_le.trans hq) hdegreeL
    (by simpa only [ι, aeval_map_algebraMap] using ht)
    (by simpa only [hrt, ι, aeval_map_algebraMap] using ht')
    (by simp [hp4]) (by simp [hq4]) (by simp [hp8]) (by simp [hq8])
  have hcoord : t' = t := by simpa only [hr1, map_one, one_mul] using hrt.symm
  refine ⟨hcoord, Polynomial.map_injective ι ι.injective heq, (algebraMap K E).injective ?_⟩
  exact mul_right_cancel₀ (pow_ne_zero a ht0) (hcoord ▸ hblock.symm)

end HereditaryAtomicity.CharTwoCounterexample
