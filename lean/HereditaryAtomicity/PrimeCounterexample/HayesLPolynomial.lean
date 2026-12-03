import HereditaryAtomicity.PrimeCounterexample.HayesCharacterCount
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Polynomiality of nonprincipal Hayes L-series

In degrees where the two coefficient windows are disjoint every invertible
class occurs equally often among the monic polynomials coprime to `X`.
Character orthogonality therefore makes the nonprincipal L-series polynomial.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset
open scoped Classical

/-- Monic degree-`n` polynomials invertible at the origin. -/
abbrev MonicUnitPolynomials (k : Type*) [Field k] (n : ℕ) :=
  {f : k[X] // f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0}

variable {k : Type*} [Field k]

instance [Finite k] (n : ℕ) : Finite (MonicUnitPolynomials k n) :=
  Finite.of_injective (fun f : MonicUnitPolynomials k n => Polynomial.toFn (n+1) f.val) (by
    intro f g he
    apply Subtype.ext
    have hfe := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : f.val.natDegree < n + 1)
    have hge := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : g.val.natDegree < n + 1)
    exact hfe.symm.trans ((congrArg (ofFn (n + 1)) he).trans hge))

/-- The class used in the degree-by-degree Dirichlet series. -/
noncomputable def polynomialHayesClass (l r : ℕ) {n : ℕ} (f : MonicUnitPolynomials k n) :
    HayesClassGroup k l r := hayesClass l r f.val f.property.1 f.property.2.2

/-- In each Hayes class, the coefficients in the middle interval are free
coordinates. Translating a representative by `X^(r+1)` times an arbitrary
polynomial supported in that interval gives the entire fibre. -/
theorem natCard_polynomialHayesClass_fibre [Fintype k] {n l r : ℕ} (hfit : l + (r + 1) ≤ n)
    (a : HayesClassGroup k l r) :
    Nat.card {f : MonicUnitPolynomials k n // polynomialHayesClass l r f = a} =
      (Fintype.card k) ^ (n - l - (r + 1)) := by
  obtain ⟨g, hg, hdeg, hc, hga⟩ := exists_monic_of_hayesClass hfit a
  let w := n - l - (r + 1)
  let mid (c : Fin w → k) := X ^ (r+1) * ofFn w c
  have hlow (c : Fin w → k) (j : ℕ) (hj : j < r + 1) : (mid c).coeff j = 0 := by
    simp [mid, coeff_X_pow_mul', Nat.not_le_of_gt hj]
  have hhigh (c : Fin w → k) (j : ℕ) (hj : r + 1 + w ≤ j) : (mid c).coeff j = 0 := by
    simp [mid, coeff_X_pow_mul', show r + 1 ≤ j by omega,
      ofFn_coeff_eq_zero_of_ge c (show w ≤ j - (r + 1) by omega)]
  have hslot (c : Fin w → k) (j : Fin w) : (mid c).coeff (r + 1 + j.val) = c j := by
    simp [mid, coeff_X_pow_mul']
  have hsmall (c : Fin w → k) : (mid c).natDegree < n := by
    by_cases hz : ofFn w c = 0
    · simp only [mid, hz, mul_zero, natDegree_zero]
      omega
    · apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow]
      have h := ofFn_natDegree_lt (Nat.pos_of_ne_zero (ne_zero_of_ofFn_ne_zero hz)) c
      have hstop : r + 1 + w ≤ n := by dsimp [w]; omega
      omega
  have hmon (c : Fin w → k) : (g + mid c).IsMonicOfDegree n :=
    (show g.IsMonicOfDegree n from ⟨hdeg, hg⟩).add_right (hsmall c)
  have hconst (c : Fin w → k) : (g + mid c).coeff 0 ≠ 0 := by
    simpa only [coeff_add, hlow c 0 (by omega), add_zero] using hc
  let z (c : Fin w → k) : MonicUnitPolynomials k n :=
    ⟨g + mid c, (hmon c).monic, (hmon c).natDegree_eq, hconst c⟩
  have hclass (c : Fin w → k) : polynomialHayesClass l r (z c) = a := by
    rw [← hga]
    apply (hayesClass_eq_iff_matches (by omega : l ≤ n) g _ hg (hmon c).monic hdeg
      (hmon c).natDegree_eq hc (hconst c)).mpr
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := j.isLt
      have hwidth : r + 1 + w ≤ n - (j.val + 1) := by dsimp [w]; omega
      rw [coeff_add, hhigh c _ hwidth, add_zero]
    · rw [coeff_add, hlow c j.val j.isLt, add_zero]
  let toFibre (c : Fin w → k) : {f : MonicUnitPolynomials k n // polynomialHayesClass l r f = a} :=
    ⟨z c, hclass c⟩
  have hbij : Function.Bijective toFibre := by
    constructor
    · intro c c' h
      funext j
      have he := congrArg (fun v : {f : MonicUnitPolynomials k n // polynomialHayesClass l r f = a} =>
        v.val.val.coeff (r + 1 + j.val)) h
      change (g + mid c).coeff _ = (g + mid c').coeff _ at he
      simpa only [coeff_add, hslot, add_right_inj] using he
    · intro f
      let c (j : Fin w) := f.val.val.coeff (r + 1 + j.val) - g.coeff (r + 1 + j.val)
      refine ⟨c, Subtype.ext (Subtype.ext ?_)⟩
      have hh := (hayesClass_eq_iff_matches (by omega : l ≤ n) g f.val.val hg f.val.property.1
        hdeg f.val.property.2.1 hc f.val.property.2.2).mp (f.property.trans hga.symm)
      ext j
      change (g + mid c).coeff j = f.val.val.coeff j
      rw [coeff_add]
      by_cases hj : j < r + 1
      · rw [hlow c j hj, add_zero]
        exact (hh.2 ⟨j, hj⟩).symm
      by_cases hjw : j < r + 1 + w
      · let t : Fin w := ⟨j - (r + 1), by omega⟩
        have ht : r + 1 + t.val = j := by dsimp [t]; omega
        have hx := hslot c t
        rw [ht] at hx
        rw [hx]
        simp only [c, ht, add_sub_cancel]
      rw [hhigh c j (by omega), add_zero]
      by_cases hjn : j < n
      · have ht : n - (j + 1) < l := by dsimp [w] at hjw; omega
        simpa only [show n - (n - (j + 1) + 1) = j by omega] using (hh.1 ⟨_, ht⟩).symm
      by_cases heq : j = n
      · subst j
        simpa only [hdeg, f.val.property.2.1] using
          hg.coeff_natDegree.trans f.val.property.1.coeff_natDegree.symm
      · have hd := f.val.property.2.1
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : f.val.val.natDegree < j)]
  rw [Nat.card_congr (Equiv.ofBijective toFibre hbij).symm, Nat.card_eq_fintype_card]
  simp [w]

/-- The degree-`n` coefficient of the Dirichlet series of a Hayes character. -/
noncomputable def hayesLCoeff (k : Type*) [Field k] [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (n : ℕ) : ℂ :=
  let _ : Fintype (MonicUnitPolynomials k n) := Fintype.ofFinite _
  ∑ f : MonicUnitPolynomials k n, χ (Additive.ofMul (polynomialHayesClass l r f))

/-- Uniformity in disjoint coefficient windows kills every nonprincipal
coefficient from degree `l+r+1` on. -/
theorem hayesLCoeff_eq_zero [Fintype k] {l r n : ℕ} (hfit : l + (r + 1) ≤ n)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (hχ : χ ≠ 0) :
    hayesLCoeff k l r χ n = 0 := by
  let G := HayesClassGroup k l r
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (MonicUnitPolynomials k n) := Fintype.ofFinite _
  let cls : MonicUnitPolynomials k n → G := polynomialHayesClass l r
  let coeff := ((Fintype.card k) ^ (n - l - (r+1)) : ℕ)
  have hfib (a : G) : Fintype.card {f // cls f = a} = coeff := by
    rw [Fintype.card_eq_nat_card]
    exact natCard_polynomialHayesClass_fibre hfit a
  have htriv : ∑ a : G, χ (Additive.ofMul a) = 0 := by
    calc
      _ = ∑ x : Additive G, χ x := Additive.ofMul.sum_comp _
      _ = 0 := by rw [AddChar.sum_eq_ite, ite_eq_right hχ]
  calc
    _ = ∑ u : (a : G) × {f // cls f = a}, χ (Additive.ofMul u.1) := by
      change (∑ f, χ (Additive.ofMul (cls f))) = _
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv cls).symm
      intro f
      rfl
    _ = ∑ a : G, ∑ _ : {f // cls f = a}, χ (Additive.ofMul a) :=
      Fintype.sum_sigma (fun u => χ (Additive.ofMul u.1))
    _ = ∑ a : G, (coeff : ℂ) * χ (Additive.ofMul a) := by
      simp only [Finset.sum_const, Finset.card_univ, hfib, nsmul_eq_mul]
    _ = 0 := by rw [← Finset.mul_sum, htriv, mul_zero]

/-- The polynomial representing the nonprincipal character's L-series. -/
noncomputable def hayesLPolynomial (k : Type*) [Field k] [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) : ℂ[X] :=
  ofFn (l + (r + 1)) (fun j => hayesLCoeff k l r χ j.val)

theorem degree_hayesLPolynomial_lt [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) :
    (hayesLPolynomial k l r χ).degree < l + (r + 1 : ℕ) := ofFn_degree_lt _

theorem hayesLPolynomial_toPowerSeries [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) (hχ : χ ≠ 0) :
    (hayesLPolynomial k l r χ).toPowerSeries = PowerSeries.mk (hayesLCoeff k l r χ) := by
  ext n
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  by_cases hn : n < l + (r + 1)
  · exact ofFn_coeff_eq_val_of_lt _ hn
  · exact (ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn)).trans
      (hayesLCoeff_eq_zero (Nat.le_of_not_gt hn) χ hχ).symm

/-- The unique monic polynomial of degree zero is one, and its Hayes class
is the identity. -/
theorem hayesLCoeff_zero [Fintype k] (l r : ℕ) (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) :
    hayesLCoeff k l r χ 0 = 1 := by
  let onePoly : MonicUnitPolynomials k 0 := ⟨1, monic_one, natDegree_one, by simp⟩
  have huniq (f : MonicUnitPolynomials k 0) : f = onePoly :=
    Subtype.ext (eq_one_of_monic_natDegree_zero f.property.1 f.property.2.1)
  have hclass : polynomialHayesClass l r onePoly = 1 := by
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      change AdjoinRoot.mk _ (1 : k[X]).reverse = 1
      rw [← C_1, reverse_C, C_1, map_one]
    · apply Units.ext
      exact map_one _
  unfold hayesLCoeff
  rw [Finset.sum_eq_single onePoly]
  · simp [hclass]
  · intro b _ hb
    exact (hb (huniq b)).elim
  · simp

theorem hayesLPolynomial_coeff_zero [Fintype k] (l r : ℕ)
    (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ) : (hayesLPolynomial k l r χ).coeff 0 = 1 := by
  unfold hayesLPolynomial
  rw [ofFn_coeff_eq_val_of_lt _ (by omega : 0 < l + (r + 1))]
  exact hayesLCoeff_zero l r χ

/-- The logarithmic-derivative identity needed for the prime-power counts.
The roots of the reversed polynomial are counted with multiplicity. -/
def HayesPowerSumFormula (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Prop :=
  ∀ (N l r : ℕ) [NeZero N], l + (r + 1) ≤ N →
    let F := FiniteField.Extension k p N
    let _ : Fintype F := Fintype.ofFinite F
    ∀ χ : AddChar (Additive (HayesClassGroup k l r)) ℂ, χ ≠ 0 →
      ∑ t : Fˣ, χ (extensionPointClass k N l r t) =
        -(((hayesLPolynomial k l r χ).reverse.roots.map (fun z => z ^ N)).sum)

/-- The needed Riemann hypothesis for the two-ended Hayes characters. The
upper bound includes the trivial reciprocal roots of imprimitive characters. -/
def HayesReciprocalRootBound (k : Type*) [Field k] [Fintype k] : Prop :=
  ∀ (l r : ℕ) (χ : AddChar (Additive (HayesClassGroup k l r)) ℂ), χ ≠ 0 →
    ∀ z ∈ (hayesLPolynomial k l r χ).reverse.roots, ‖z‖ ≤ Real.sqrt (Fintype.card k)

private theorem norm_powerSum_le (s : Multiset ℂ) (N : ℕ) {B : ℝ}
    (h : ∀ z ∈ s, ‖z‖ ≤ B) : ‖(s.map (fun z => z ^ N)).sum‖ ≤ s.card * B ^ N := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have hz := pow_le_pow_left₀ (norm_nonneg z) (h z (Multiset.mem_cons_self ..)) N
    have ht := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [add_mul, one_mul]
    apply (norm_add_le ..).trans
    rw [norm_pow]
    linarith only [hz, ht]

/-- A power-sum formula and the reciprocal-root estimate imply the stated
Hsu estimate, with its original normalization and constants. -/
theorem hsuCoefficientEstimate_of_reciprocalRootBound [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hformula : HayesPowerSumFormula k p)
    (hrh : HayesReciprocalRootBound k) : HsuCoefficientEstimate k := by
  apply hsuCoefficientEstimate_of_hayesCharacterEstimate p
  intro N l r _ hfit F _ χ hχ
  rw [hformula N l r hfit χ hχ, norm_neg]
  let P := hayesLPolynomial k l r χ
  have hdeg : P.natDegree ≤ l + (r + 1) :=
    (ofFn_natDegree_lt (by omega : 1 ≤ l + (r + 1)) _).le
  have hcard : P.reverse.roots.card ≤ l + (r + 1) :=
    P.reverse.card_roots'.trans (P.reverse_natDegree_le.trans hdeg)
  have hb := norm_powerSum_le P.reverse.roots N (hrh l r χ hχ)
  have hpow : Real.sqrt (Fintype.card k) ^ N = (Fintype.card k : ℝ) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [hpow] at hb
  apply hb.trans
  gcongr
  exact_mod_cast hcard

end HereditaryAtomicity.PrimeCounterexample
