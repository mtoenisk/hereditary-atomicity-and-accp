import HereditaryAtomicity.PrimeCounterexample.MixedLinearPencil
import HereditaryAtomicity.PrimeCounterexample.MixedSimpleTangency

/-! # The constant-translation line through a tagged simple tangent

The outer variable is the graph coordinate and the coefficient variable is the
translation of the constant term of the cubic. At the tangent coordinate the
marked polynomial is a unit times the translation parameter.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTangentLine

open Polynomial MixedSpecialization OrdinaryPresentation
open scoped Polynomial

variable {K I J : Type*} [Field K] [Fintype J]

open Classical in
/-- Coefficient of the cubic parameter in a mixed graph. -/
def slope (e : K) (m : ℕ) : K[X] := if e = 0 then 1 else X ^ m

/-- Translate the constant coefficient of the cubic by the negative of the
parameter on the line. -/
def taggedLine (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ)
    (c : Parameters K) : K[X][X] :=
  ((taggedGraph e w h slot m n).eval (polynomial c)).map C - C X * (slope e m).map C

/-- The line polynomial is already the evaluation of the coefficient-extended
graph at the translated cubic, before specializing the translation parameter. -/
theorem taggedLine_eq_graph_eval (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ)
    (c : Parameters K) :
    taggedLine e w h slot m n c =
      ((taggedGraph e w h slot m n).map (mapRingHom C)).eval ((polynomial c).map C - C X) := by
  classical
  by_cases he : e = 0 <;>
    simp [taggedLine, taggedGraph, graph, slope, he] <;> ring

private theorem specialize_constants (P : K[X]) (t : K) :
    (P.map C).map (evalRingHom t) = P := by
  rw [Polynomial.map_map]
  have hc : (evalRingHom t).comp C = RingHom.id K := RingHom.ext fun _ => eval_C
  rw [hc, Polynomial.map_id]

/-- Every specialization is the original graph evaluated at the translated cubic. -/
theorem taggedLine_specialize (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ)
    (c : Parameters K) (t : K) :
    (taggedLine e w h slot m n c).map (evalRingHom t) =
      (taggedGraph e w h slot m n).eval (polynomial c - C t) := by
  classical
  simp only [taggedLine, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    specialize_constants, coe_evalRingHom, eval_X]
  by_cases he : e = 0 <;> simp [taggedGraph, graph, he, slope] <;> ring

@[simp] theorem taggedLine_specialize_zero (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ)
    (c : Parameters K) :
    (taggedLine e w h slot m n c).map (evalRingHom 0) =
      (taggedGraph e w h slot m n).eval (polynomial c) := by
  simp [taggedLine_specialize]

open Classical in
private theorem fibre_degree (e w : K) (h : J → K) (slot : J → ℕ) {m n : ℕ}
    (c : Parameters K) (hn : 6 < n) (hs : ∀ j, slot j < n) :
    ((taggedGraph e w h slot m n).eval (polynomial c)).IsMonicOfDegree
      (if e = 0 then n else m + n) := by
  unfold taggedGraph polynomial
  rw [eval_graph_cubic]
  exact taggedFibre_isMonicOfDegree e w h slot _ _ _ _ hn hs

open Classical in
theorem taggedLine_monicOfDegree (e w : K) (h : J → K) (slot : J → ℕ) {m n : ℕ}
    (c : Parameters K) (hn : 6 < n) (hs : ∀ j, slot j < n) :
    (taggedLine e w h slot m n c).IsMonicOfDegree (if e = 0 then n else m + n) := by
  have hd := fibre_degree (m := m) e w h slot c hn hs
  apply IsMonicOfDegree.sub ⟨(hd.monic.natDegree_map C).trans hd.natDegree_eq, hd.monic.map C⟩
  apply (natDegree_C_mul_le ..).trans_lt
  apply natDegree_map_le.trans_lt
  by_cases he : e = 0 <;> simp [slope, he] <;> omega

private theorem primitive_at (e w : K) (h : J → K) (slot : J → ℕ) {m n : ℕ} (hm : 0 < m)
    (c : Parameters K) (t : K) (ht : (slope e m).eval t = 0) :
    ((taggedGraph e w h slot m n).eval (polynomial c)).eval t ≠ 0 := by
  classical
  by_cases he : e = 0
  · simp [slope, he] at ht
  · have hz : t = 0 := by simpa [slope, he, hm.ne'] using ht
    simp [taggedGraph, graph, he, hz, ratioEliminant, hm.ne']

/-- The fraction-field polynomial of every component of the translation line
is irreducible over the rational function field. -/
theorem taggedLine_irreducible [IsAlgClosed K] (e w : K) (h : J → K) (slot : J → ℕ)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, slot j < n) (c : Parameters K) :
    Irreducible ((taggedLine e w h slot m n c).map (algebraMap K[X] (RatFunc K))) := by
  classical
  let U := (taggedGraph e w h slot m n).eval (polynomial c)
  let V := slope e m
  have huv : IsCoprime U V := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
    intro x
    simp only [coe_aeval_eq_eval]
    exact or_iff_not_imp_right.mpr (fun hz => primitive_at e w h slot hm c x (not_ne_iff.mp hz))
  have hv : V ≠ 0 := by by_cases he : e = 0 <;> simp [V,slope,he]
  have hd := (fibre_degree (m := m) e w h slot c hn hs).natDegree_eq
  have hu : 0 < U.natDegree := by dsimp only [U]; rw [hd]; split <;> omega
  have hi := irreducible_linearPencil_fractionRing (RatFunc K) U (-V)
    ((IsCoprime.neg_right_iff _ _).mpr huv) (neg_ne_zero.mpr hv) (hu.trans_le (le_max_left ..))
  have halg : (algebraMap K[X] (RatFunc K)).comp C = algebraMap K (RatFunc K) :=
    (IsScalarTower.algebraMap_eq K K[X] (RatFunc K)).symm
  rw [taggedLine, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, Polynomial.map_map, halg]
  simpa only [Polynomial.map_neg, mul_neg, sub_eq_add_neg, U, V] using hi

private theorem eval_associated (e w : K) (h : J → K) (slot : J → ℕ) {m n : ℕ}
    (hm : 0 < m) (c : Parameters K) (a : K)
    (ha : ((taggedGraph e w h slot m n).eval (polynomial c)).eval a = 0) :
    Associated ((taggedLine e w h slot m n c).eval (C a)) X := by
  have hv : (slope e m).eval a ≠ 0 := fun hz => primitive_at e w h slot hm c a hz ha
  rw [taggedLine, eval_sub, eval_mul, eval_C, eval_map_apply, eval_map_apply, ha, map_zero,
    zero_sub, ← mul_neg, ← map_neg]
  exact (associated_mul_unit_right _ _ (isUnit_C.mpr (neg_ne_zero.mpr hv).isUnit)).symm

/-- Geometric simple roots in the residual factors detect nonzero derivatives
and distinguish the specializations of the distinct components. -/
private theorem residual_witnesses [IsAlgClosed K] [DecidableEq I]
    (U R : I → K[X]) (i₀ : I) (a : K) (hdeg : ∀ i, 2 < (U i).natDegree)
    (hfac : ∀ i, U i = (if i = i₀ then (X-C a)^2 else 1) * R i)
    (hr : ∀ i, (R i).Separable ∧ (R i).eval a ≠ 0)
    (hp : Pairwise fun i j => IsCoprime (R i) (R j)) :
    (∀ i, (U i).derivative ≠ 0) ∧ Function.Injective U := by
  let B (i : I) : K[X] := if i = i₀ then (X-C a)^2 else 1
  have fac (i) : U i = B i * R i := hfac i
  have hB (i) : (B i).natDegree ≤ 2 := by
    by_cases hi : i = i₀ <;> simp [B,hi,natDegree_pow]
  have hR (i) : 0 < (R i).natDegree := by
    have hh := hdeg i
    rw [fac] at hh
    have hle := natDegree_mul_le (p := B i) (q := R i)
    have := hB i
    omega
  choose x hx using fun i => IsAlgClosed.exists_root (R i)
    (natDegree_pos_iff_degree_pos.mp (hR i)).ne'
  have hroot (i) : (R i).eval (x i) = 0 := hx i
  have haway (i) : x i ≠ a := fun he => (hr i).2 (he ▸ hroot i)
  have hBx (j i) : (B j).eval (x i) ≠ 0 := by
    by_cases hj : j = i₀ <;> simp [B,hj,sub_ne_zero.mpr (haway i)]
  constructor
  · intro i hz
    have hder : (R i).derivative.eval (x i) ≠ 0 := by
      simpa only [coe_aeval_eq_eval] using
        (hr i).1.aeval_derivative_ne_zero (x := x i) (by simpa only [coe_aeval_eq_eval] using hroot i)
    have he := congrArg (eval (x i)) hz
    rw [fac, derivative_mul, eval_add, eval_mul, eval_mul, hroot, mul_zero, zero_add, eval_zero] at he
    exact mul_ne_zero (hBx i i) hder he
  · intro i j hij
    by_contra hne
    have hneval : (R j).eval (x i) ≠ 0 := by
      have h := aeval_ne_zero_of_isCoprime (hp hne) (x i)
      simpa only [coe_aeval_eq_eval, hroot, ne_eq, not_true_eq_false, false_or] using h
    have he := congrArg (eval (x i)) hij
    rw [fac i, fac j, eval_mul, eval_mul, hroot, mul_zero] at he
    exact mul_ne_zero (hBx j i) hneval he.symm

open Classical in
/-- An actual joint line in the four cubic coefficient parameters, with
separable product on its generic fibre and transverse marked double point. -/
theorem exists_tagged_tangent_line [Infinite K] [IsAlgClosed K] [Fintype I]
    (e w : I → K) (h : I → J → K) (htags : Function.Injective h) (slot : J → ℕ)
    (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) (i₀ : I) :
    ∃ (c : Parameters K) (a : K) (R : I → K[X]), c.2.2.2 ≠ 0 ∧
      let F (i : I) := taggedLine (e i) (w i) (h i) slot m n c
      (∀ i, (F i).Monic) ∧ (∏ i, (F i).map (algebraMap K[X] (RatFunc K))).Separable ∧
      Associated ((F i₀).eval (C a)) X ∧
      (∀ i, (F i).map (evalRingHom 0) = (if i = i₀ then (X-C a)^2 else 1) * R i) ∧
      (∀ i, (R i).Separable ∧ (R i).eval a ≠ 0) ∧
      Pairwise (fun i j => IsCoprime (R i) (R j)) := by
  obtain ⟨c,a,R,hc,hfac,hr,hpair,_⟩ :=
    MixedSimpleTangency.exists_simple_tangent_tagged e w h htags slot hslot hm hn hs i₀
  let U (i : I) := (taggedGraph (e i) (w i) (h i) slot m n).eval (polynomial c)
  let F (i : I) := taggedLine (e i) (w i) (h i) slot m n c
  let φ := algebraMap K[X] (RatFunc K)
  let G (i : I) := (F i).map φ
  have hmon (i) : (F i).Monic := (taggedLine_monicOfDegree _ _ _ _ c hn fun j => (hs j).2).monic
  have hirr (i) : Irreducible (G i) := taggedLine_irreducible _ _ _ _ hm hn (fun j => (hs j).2) c
  have hspec (i) : (F i).map (evalRingHom 0) = U i := taggedLine_specialize_zero ..
  have hdeg (i) : 2 < (U i).natDegree := by
    dsimp only [U]
    rw [(fibre_degree _ _ _ _ c hn (fun j => (hs j).2)).natDegree_eq]
    split <;> omega
  obtain ⟨hd,hinj⟩ := residual_witnesses U R i₀ a hdeg hfac hr hpair
  have hinclf := Polynomial.map_injective φ (IsFractionRing.injective K[X] (RatFunc K))
  have hcop : Pairwise (fun i j => IsCoprime (G i) (G j)) := by
    intro i j hij
    apply (hirr i).coprime_iff_not_dvd.mpr
    intro hdiv
    have heq := eq_of_monic_of_associated ((hmon i).map φ) ((hmon j).map φ)
      ((hirr i).associated_of_dvd (hirr j) hdiv)
    exact hij (hinj ((hspec i).symm.trans
      ((congrArg (Polynomial.map (evalRingHom 0)) (hinclf heq)).trans (hspec j))))
  have hsep (i) : (G i).Separable := by
    apply (separable_iff_derivative_ne_zero (hirr i)).mpr
    intro he
    change ((F i).map φ).derivative = 0 at he
    rw [derivative_map, ← Polynomial.map_zero φ] at he
    have hz := congrArg (Polynomial.map (evalRingHom 0)) (hinclf he)
    rw [← derivative_map, hspec, Polynomial.map_zero] at hz
    exact hd i hz
  refine ⟨c,a,R,hc,hmon,separable_prod hcop hsep,?_,fun i => (hspec i).trans (hfac i),hr,hpair⟩
  apply eval_associated _ _ _ _ hm c a
  rw [hfac]
  simp

end HereditaryAtomicity.PrimeCounterexample.MixedTangentLine
