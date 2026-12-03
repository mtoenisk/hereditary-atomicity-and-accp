import HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
import HereditaryAtomicity.CharTwoCounterexample.Specialization

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Finite critical fibres of the characteristic-two ordinary cover

The coefficient slots separate the old geometric labels. The parameters β
and η then separate the nonzero critical points and their values across all
labels of a finite protected family of ordinary covers.
-/

open Polynomial
open scoped Polynomial

namespace HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover

variable {K : Type*} [Field K]

/-- The numerator of the derivative of the rational parameter function. -/
noncomputable def criticalNumerator (slots : Finset ℕ) (h : ℕ → K) (β e : K) : K[X] :=
  evenPart slots h β + C e

theorem criticalNumerator_eval_beta (slots : Finset ℕ) (h : ℕ → K) (β e r : K) :
    (criticalNumerator slots h β e).eval r =
      β * r ^ 2 + (criticalNumerator slots h 0 e).eval r := by
  simp [criticalNumerator, evenPart]
  ring

/-- Distinct geometric labels are separated already by the constant term or one
of the old generators in their distinct coefficient slots. -/
theorem criticalNumerator_injective_of_labels {ι : Type*}
    (slots : Finset ℕ) (h : ι → ℕ → K) (e : ι → K)
    (hlabel : ∀ i j, e i = e j → (∀ n ∈ slots, h i n = h j n) → i = j) :
    Function.Injective (fun i => criticalNumerator slots (h i) 0 (e i)) := by
  intro i j hij
  have hl : low slots (h i) 0 0 0 (-(e i)) = low slots (h j) 0 0 0 (-(e j)) := by
    simpa [criticalNumerator, low] using hij
  apply hlabel
  · have h0 := congrArg (fun p : K[X] => p.coeff 0) hl
    have hslot (j : ℕ) : 0 ≠ slotDegree j := by unfold slotDegree; omega
    simpa [coeff_low, hslot] using h0
  · intro n hn
    simpa only [coeff_low_slot _ _ _ _ _ _ hn] using congrArg (fun p : K[X] => p.coeff (slotDegree n)) hl

/-- Only finitely many β can give two different protected labels a common
nonzero critical root. The same exceptional set works for all pairs. -/
theorem exists_finite_bad_beta {ι : Type*} [Finite ι]
    (slots : Finset ℕ) (h : ι → ℕ → K) (e : ι → K)
    (hlabel : Function.Injective (fun i => criticalNumerator slots (h i) 0 (e i))) :
    ∃ bad : Finset K, 0 ∈ bad ∧ ∀ β ∉ bad, ∀ i j : ι, ∀ r : K, r ≠ 0 →
      (criticalNumerator slots (h i) β (e i)).eval r = 0 →
      (criticalNumerator slots (h j) β (e j)).eval r = 0 → i = j := by
  classical
  let _ := Fintype.ofFinite ι
  let F (i : ι) := criticalNumerator slots (h i) 0 (e i)
  let badPair (i j : ι) :=
    (F i - F j).roots.toFinset.image (fun r => -(F i).eval r / r ^ 2)
  refine ⟨insert 0 (Finset.univ.biUnion fun i => Finset.univ.biUnion (badPair i)), by simp, ?_⟩
  intro β hβ i j r hr hi hj
  by_contra hne
  rw [criticalNumerator_eval_beta] at hi hj
  have hroot : r ∈ (F i - F j).roots := by
    apply (Polynomial.mem_roots (sub_ne_zero.mpr (hlabel.ne hne))).mpr
    change (F i - F j).eval r = 0
    rw [eval_sub]
    change β * r ^ 2 + (F i).eval r = 0 at hi
    change β * r ^ 2 + (F j).eval r = 0 at hj
    linear_combination hi - hj
  have hβeq : -(F i).eval r / r ^ 2 = β := by
    apply (div_eq_iff (pow_ne_zero 2 hr)).mpr
    change β * r ^ 2 + (F i).eval r = 0 at hi
    linear_combination -hi
  apply hβ
  apply Finset.mem_insert_of_mem
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hroot, hβeq⟩

/-- A split polynomial with two different nonzero coefficients has a nonzero
root: a polynomial whose roots all vanish is a monomial. -/
private theorem exists_nonzero_root_of_two_coeffs [IsAlgClosed K]
    (p : K[X]) {i j : ℕ} (hij : i ≠ j) (hi : p.coeff i ≠ 0) (hj : p.coeff j ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ p.eval r = 0 := by
  classical
  by_contra! hall
  have hrep : p.roots = Multiset.replicate p.roots.card 0 := by
    apply Multiset.eq_replicate_of_mem
    intro r hr
    by_contra hn
    exact hall r hn (Polynomial.isRoot_of_mem_roots hr)
  have hprod := (IsAlgClosed.splits p).eq_prod_roots
  nth_rw 1 [hrep] at hprod
  simp only [Multiset.map_replicate, C_0, sub_zero, Multiset.prod_replicate] at hprod
  have heq (n : ℕ) (hn : p.coeff n ≠ 0) : n = p.roots.card := by
    by_contra h
    apply hn
    simpa [coeff_C_mul_X_pow, h] using congrArg (fun f : K[X] => f.coeff n) hprod
  exact hij ((heq i hi).trans (heq j hj).symm)

theorem criticalNumerator_coeff_two (slots : Finset ℕ) (h : ℕ → K) (β e : K) :
    (criticalNumerator slots h β e).coeff 2 = β := by
  have hslot (j : ℕ) : 2 ≠ slotDegree j := by unfold slotDegree; omega
  simp [criticalNumerator, evenPart, finsetSum_coeff, hslot]

theorem criticalNumerator_coeff_eight (slots : Finset ℕ) (h : ℕ → K) (β e : K) :
    (criticalNumerator slots h β e).coeff 8 = 1 := by
  have hslot (j : ℕ) : 8 ≠ slotDegree j := by unfold slotDegree; omega
  simp [criticalNumerator, evenPart, finsetSum_coeff, hslot]

/-- Every protected label has a nonzero critical point after β is chosen
nonzero, including labels at which the old endpoint vanishes. -/
theorem exists_nonzero_critical_root [IsAlgClosed K]
    (slots : Finset ℕ) (h : ℕ → K) {β : K} (hβ : β ≠ 0) (e : K) :
    ∃ r : K, r ≠ 0 ∧ (criticalNumerator slots h β e).eval r = 0 := by
  apply exists_nonzero_root_of_two_coeffs _ (by decide : 2 ≠ 8)
  · rwa [criticalNumerator_coeff_two]
  · rw [criticalNumerator_coeff_eight]
    exact one_ne_zero

/-- At a nonzero critical root r of the degree-M equation, the branch value is
r^(M−1)+ηr². Outside a finite set of η all these values are distinct and
every prescribed quadratic coefficient is nonzero. -/
theorem exists_finite_bad_eta [CharP K 2] (roots : Finset K) (M : ℕ) (β : K) :
    ∃ bad : Finset K, ∀ η ∉ bad,
      Set.InjOn (fun r : K => r ^ (M-1) + η * r ^ 2) (roots : Set K) ∧
      ∀ r ∈ roots, r ≠ 0 → (M.choose 2 : K) * r ^ (M-2) + β + η * r ≠ 0 := by
  classical
  let collision (p : K × K) := (p.2 ^ (M-1) - p.1 ^ (M-1)) / (p.1 ^ 2 - p.2 ^ 2)
  let degenerate (r : K) := -((M.choose 2 : K) * r ^ (M-2) + β) / r
  refine ⟨(roots ×ˢ roots).image collision ∪ roots.image degenerate, ?_⟩
  intro η hη
  constructor
  · intro x hx y hy hxy
    by_contra hne
    have h2 : x ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.mpr (CharTwo.sq_injective.ne hne)
    have hcoll : collision (x, y) = η := by
      change _ / _ = _
      apply (div_eq_iff h2).mpr
      dsimp only at hxy
      linear_combination -hxy
    exact hη (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, hcoll⟩))
  · intro r hr hr0 hzero
    have hd : degenerate r = η := by
      apply (div_eq_iff hr0).mpr
      linear_combination -hzero
    exact hη (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,hr,hd⟩))

/-- Choose finite exceptional parameter lists for all labels. At every
admissible pair the branch value recovers both the old label and its nonzero
critical root, and its quadratic coefficient does not vanish. -/
theorem finite_exclusions_for_critical_fibres [CharP K 2] {ι : Type*} [Finite ι]
    (slots : Finset ℕ) (h : ι → ℕ → K) (e : ι → K) (M : ℕ) (hM : 1 < M)
    (hlabel : ∀ i j, e i = e j → (∀ n ∈ slots, h i n = h j n) → i = j) :
    ∃ badβ : Finset K, 0 ∈ badβ ∧ ∀ β ∉ badβ, ∃ badη : Finset K, ∀ η ∉ badη,
      (∀ (i j : ι) (r s : K), r ≠ 0 → s ≠ 0 →
        (criticalNumerator slots (h i) β (e i)).eval r = 0 →
        (criticalNumerator slots (h j) β (e j)).eval s = 0 →
        r ^ (M-1) + η * r ^ 2 = s ^ (M-1) + η * s ^ 2 → i = j ∧ r = s) ∧
      (∀ (i : ι) (r : K), r ≠ 0 → (criticalNumerator slots (h i) β (e i)).eval r = 0 →
        (M.choose 2 : K) * r ^ (M-2) + β + η * r ≠ 0 ∧
          r ^ (M-1) + η * r ^ 2 ≠ 0) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨badβ, hb0, hgoodβ⟩ := exists_finite_bad_beta slots h e
    (criticalNumerator_injective_of_labels slots h e hlabel)
  refine ⟨badβ, hb0, fun β hβ => ?_⟩
  let rootSet := insert 0 (Finset.univ.biUnion fun i =>
    (criticalNumerator slots (h i) β (e i)).roots.toFinset)
  have hmem (i : ι) (r : K) (hr : (criticalNumerator slots (h i) β (e i)).eval r = 0) :
      r ∈ rootSet := by
    have hne : criticalNumerator slots (h i) β (e i) ≠ 0 := by
      intro heq
      have hx := congrArg (fun f : K[X] => f.coeff 8) heq
      simp [criticalNumerator_coeff_eight] at hx
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hr)⟩)
  obtain ⟨badη, hgoodη⟩ := exists_finite_bad_eta rootSet M β
  refine ⟨badη, fun η hη => ?_⟩
  obtain ⟨hinj, hquadratic⟩ := hgoodη η hη
  constructor
  · intro i j r s hr _ hri hsj heq
    obtain rfl := hinj (hmem i r hri) (hmem j s hsj) heq
    exact ⟨hgoodβ β hβ i j r hr hri hsj, rfl⟩
  · intro i r hr heval
    refine ⟨hquadratic r (hmem i r heval) hr, ?_⟩
    intro hz
    apply hr
    apply hinj (hmem i r heval) (Finset.mem_insert_self ..)
    simpa [zero_pow (show M - 1 ≠ 0 by omega)] using hz

/-- A multiple root identifies the parameter with its branch value and
annihilates the critical numerator, including at the zero coordinate. -/
theorem critical_of_multiple_root [CharP K 2] (slots : Finset ℕ)
    (h : ℕ → K) (β η α e r : K) (ℓ : ℕ)
    (hm : 1 < (phi slots h β η α ℓ - C e).rootMultiplicity r) :
    (criticalNumerator slots h β e).eval r = 0 ∧ α = r ^ (2 * ℓ) + η * r ^ 2 := by
  let p := phi slots h β η α ℓ - C e
  change 1 < p.rootMultiplicity r at hm
  have h0 : p.eval r = 0 := by
    simpa [IsRoot] using isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p)
      (show 0 < p.rootMultiplicity r by omega)
  have h1 : p.derivative.eval r = 0 := by
    simpa [IsRoot] using isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p) hm
  have hroot : (phi slots h β η α ℓ).eval r = e := by simpa [p, sub_eq_zero] using h0
  have hd : (phi slots h β η α ℓ).derivative.eval r = 0 := by simpa [p] using h1
  have heq := root_mul_derivative slots h β η α ℓ hroot
  refine ⟨?_, ?_⟩
  · simpa [criticalNumerator, add_comm, hd] using heq.symm
  · rw [derivative_phi] at hd
    apply Eq.symm
    apply CharTwo.add_eq_zero.mp
    simpa using hd

/-- At a zero endpoint the persistent zero-coordinate sheet is removed when
forming the parameter cover. All other fibres retain the degree-M equation. -/
noncomputable def parameterFibre (slots : Finset ℕ) (h : ℕ → K)
    (β η α e : K) (ℓ : ℕ) : K[X] := by
  classical
  exact if e = 0 then (phi slots h β η α ℓ).divX else phi slots h β η α ℓ - C e

/-- Removing the persistent zero sheet preserves multiplicities at nonzero
coordinates, including the double point on each branch fibre. -/
theorem parameterFibre_rootMultiplicity_nonzero
    (slots : Finset ℕ) (h : ℕ → K) (β η α e : K) (ℓ : ℕ) {r : K} (hr : r ≠ 0) :
    (parameterFibre slots h β η α e ℓ).rootMultiplicity r =
      (phi slots h β η α ℓ - C e).rootMultiplicity r := by
  classical
  by_cases he : e = 0
  · subst e
    simp only [parameterFibre, ite_true, C_0, sub_zero]
    let p := phi slots h β η α ℓ
    change p.divX.rootMultiplicity r = p.rootMultiplicity r
    by_cases hp : p = 0
    · simp [hp]
    have hX : X * p.divX = p := X_mul_endpoint slots h β η α ℓ
    have hne : X * p.divX ≠ 0 := fun hz => hp (hX.symm.trans hz)
    have hnr : ¬(X : K[X]).IsRoot r := by simpa [IsRoot] using hr
    calc
      p.divX.rootMultiplicity r = (X * p.divX).rootMultiplicity r := by
        rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero hnr, zero_add]
      _ = p.rootMultiplicity r := congrArg (rootMultiplicity r) hX
  · simp [parameterFibre, he]

/-- None of the parameter-fibre polynomials has zero as a root above a nonzero
parameter value. This includes labels over a zero old endpoint. -/
theorem parameterFibre_not_isRoot_zero (slots : Finset ℕ) (h : ℕ → K)
    (β η α e : K) (ℓ : ℕ) (hℓ : 0 < ℓ) (hα : α ≠ 0) :
    ¬(parameterFibre slots h β η α e ℓ).IsRoot 0 := by
  classical
  by_cases he : e = 0
  · simpa [parameterFibre, he, IsRoot, endpoint_eval_zero slots h β η α ℓ hℓ] using hα
  · simp [parameterFibre, he, IsRoot, ← coeff_zero_eq_eval_zero, coeff_phi_zero]

/-- Choose a large unreserved prime-degree element in a fixed geometric
ambient field. This keeps the target field fixed as the constant field grows. -/
theorem exists_prime_degree_constant_in_algClosed
    (k Ω : Type*) [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (bound : ℕ) (degrees : Finset ℕ) (values : Finset Ω) :
    ∃ α : Ω, α ∉ values ∧ IsIntegral k α ∧ bound < (minpoly k α).natDegree ∧
      (minpoly k α).natDegree.Prime ∧ (minpoly k α).natDegree ∉ degrees := by
  classical
  let d (x : Ω) := (minpoly k x).natDegree
  obtain ⟨a, _, hlarge, hprime, hunreserved⟩ :=
    exists_prime_degree_constant_avoiding k (max bound (values.sup d)) degrees ∅
  let ι : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  have hdeg := congrArg Polynomial.natDegree (minpoly.algHom_eq ι ι.injective a)
  refine ⟨ι a, ?_, (isIntegral_algHom_iff ι ι.injective).mpr (Algebra.IsIntegral.isIntegral a),
    hdeg ▸ (le_max_left ..).trans_lt hlarge, hdeg ▸ hprime, hdeg ▸ hunreserved⟩
  intro ha
  have hle := Finset.le_sup (f := d) ha
  apply (not_lt_of_ge hle)
  change values.sup d < (minpoly k (ι a)).natDegree
  rw [hdeg]
  exact (le_max_right ..).trans_lt hlarge

section Ramification

variable [CharP K 2]

private theorem choose_four_mul_two_cast (j : ℕ) : ((4 * j).choose 2 : K) = 0 := by
  rw [Nat.choose_two_right]
  have hx : 4 * j * (4 * j - 1) = 2 * (2 * j * (4 * j - 1)) := by ring
  rw [hx, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  rw [CharTwo.two_eq_zero]
  simp

private theorem taylor_two_phi_sub (slots : Finset ℕ) (h : ℕ → K) (β η α e r : K) (ℓ : ℕ) :
    (taylor r (phi slots h β η α ℓ - C e)).coeff 2 =
      ((2 * ℓ + 1).choose 2 : K) * r ^ (2 * ℓ + 1 - 2) + β + η * r := by
  have hslot (j : ℕ) : ((slotDegree j).choose 2 : K) = 0 := choose_four_mul_two_cast (j+3)
  rw [taylor_coeff]
  simp only [phi, evenPart, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]
  simp only [map_sub, map_add, map_sum, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial,
    hasseDeriv_C 2 e (by decide), eval_add, eval_monomial, eval_finsetSum,
    hslot, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, mul_one]
  have hf : (6 : K) = 0 := by linear_combination (3 : K) * CharTwo.two_eq_zero (R := K)
  have he : (28 : K) = 0 := by linear_combination (14 : K) * CharTwo.two_eq_zero (R := K)
  have ht : (3 : K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  norm_num [show Nat.choose 8 2 = 28 by decide, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 3 2 = 3 by decide]
  rw [hf, he, ht]
  ring

omit [CharP K 2] in
private theorem rootMultiplicity_two_of_taylor {p : K[X]} {r : K} (h₀ : p.eval r = 0)
    (h₁ : p.derivative.eval r = 0) (h₂ : (taylor r p).coeff 2 ≠ 0) :
    p.rootMultiplicity r = 2 := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  have hle := natTrailingDegree_le_of_ne_zero h₂
  have hne : taylor r p ≠ 0 := by intro hz; simp [hz] at h₂
  have hn := coeff_natTrailingDegree_ne_zero.mpr hne
  have hz : (taylor r p).natTrailingDegree ≠ 0 := by
    intro heq
    rw [heq, taylor_coeff_zero, h₀] at hn
    exact hn rfl
  have ho : (taylor r p).natTrailingDegree ≠ 1 := by
    intro heq
    rw [heq, taylor_coeff_one, h₁] at hn
    exact hn rfl
  omega

/-- A critical point of a specialized ordinary cover has multiplicity exactly two
when its quadratic Taylor coefficient is nonzero. -/
theorem double_root_of_critical (slots : Finset ℕ) (h : ℕ → K) (β η e r : K) (ℓ : ℕ)
    (hcrit : (evenPart slots h β).eval r = e)
    (hquad : ((2 * ℓ + 1).choose 2 : K) * r ^ (2 * ℓ + 1 - 2) + β + η * r ≠ 0) :
    (phi slots h β η (r ^ (2 * ℓ) + η * r ^ 2) ℓ - C e).rootMultiplicity r = 2 := by
  apply rootMultiplicity_two_of_taylor
  · simp only [phi, eval_sub, eval_C, eval_add, eval_X, eval_mul, eval_pow, hcrit]
    rw [pow_succ r (2 * ℓ)]
    linear_combination r * CharTwo.add_self_eq_zero (r ^ (2 * ℓ)) +
      r ^ 3 * CharTwo.add_self_eq_zero η
  · simp only [derivative_sub, derivative_C, sub_zero, derivative_phi, eval_add, eval_X, eval_mul,
      eval_pow, eval_C]
    linear_combination CharTwo.add_self_eq_zero (r ^ (2 * ℓ)) +
      r ^ 2 * CharTwo.add_self_eq_zero η
  · rwa [taylor_two_phi_sub]

end Ramification

/-- Each protected label has a finite branch point. At each of its nonzero
critical points the specialized polynomial has multiplicity two, and all
other points on every protected polynomial above that value are simple
whenever they are roots. -/
def HasSeparatedCriticalFibres {ι : Type*} (slots : Finset ℕ)
    (h : ι → ℕ → K) (e : ι → K) (ℓ : ℕ) (β η : K) : Prop :=
  (∀ i, ∃ r : K, r ≠ 0 ∧ (criticalNumerator slots (h i) β (e i)).eval r = 0) ∧
    ∀ i (r : K), r ≠ 0 → (criticalNumerator slots (h i) β (e i)).eval r = 0 →
      let α := r ^ (2 * ℓ) + η * r ^ 2
      α ≠ 0 ∧ (phi slots (h i) β η α ℓ - C (e i)).rootMultiplicity r = 2 ∧
        ∀ j (s : K), 1 < (phi slots (h j) β η α ℓ - C (e j)).rootMultiplicity s →
          i = j ∧ r = s

theorem finite_exclusions_for_separated_critical_fibres
    [IsAlgClosed K] [CharP K 2] {ι : Type*} [Finite ι]
    (slots : Finset ℕ) (h : ι → ℕ → K) (e : ι → K) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hlabel : ∀ i j, e i = e j → (∀ n ∈ slots, h i n = h j n) → i = j) :
    ∃ B : Finset K, 0 ∈ B ∧ ∀ β ∉ B, ∃ E : Finset K, ∀ η ∉ E,
      HasSeparatedCriticalFibres slots h e ℓ β η := by
  obtain ⟨B, hB, hg⟩ := finite_exclusions_for_critical_fibres slots h e (2*ℓ+1) (by omega) hlabel
  refine ⟨B, hB, fun β hβ => ?_⟩
  obtain ⟨E, he⟩ := hg β hβ
  refine ⟨E, fun η hη => ?_⟩
  obtain ⟨hinj, hquad⟩ := he η hη
  simp only [Nat.add_sub_cancel] at hinj hquad
  have hβ0 : β ≠ 0 := fun h0 => hβ (h0 ▸ hB)
  refine ⟨fun i => exists_nonzero_critical_root slots (h i) hβ0 (e i), ?_⟩
  intro i r hr hri
  obtain ⟨h2, ha⟩ := hquad i r hr hri
  have hcrit : (evenPart slots (h i) β).eval r = e i :=
    CharTwo.add_eq_zero.mp (by simpa [criticalNumerator] using hri)
  refine ⟨ha, double_root_of_critical slots (h i) β η (e i) r ℓ hcrit h2, ?_⟩
  intro j s hm
  obtain ⟨hjs, hparam⟩ := critical_of_multiple_root slots (h j) β η _ (e j) s ℓ hm
  have hs : s ≠ 0 := by
    rintro rfl
    exact ha (by simpa [zero_pow (by omega : 2 * ℓ ≠ 0)] using hparam)
  exact hinj i j r s hr hs hri hjs hparam

open scoped IntermediateField in
/-- Successive large prime-degree constants realize the critical fibre
separation over finite constants. Additional forbidden values for η may
depend on β, as in the tangent and smoothness exclusions. -/
theorem exists_prime_parameters_with_separated_critical_fibres
    (k : Type*) [Field k] [Finite k] [IsAlgClosed K] [CharP K 2] [Algebra k K]
    {ι : Type*} [Finite ι] (slots : Finset ℕ) (h : ι → ℕ → K) (e : ι → K)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hlabel : ∀ i j, e i = e j →
      (∀ n ∈ slots, h i n = h j n) → i = j)
    (bound : ℕ) (excluded : Finset ℕ) (avoidβ : Finset K) (avoidη : K → Finset K) :
    ∃ β : K, β ∉ avoidβ ∧ bound < (minpoly k β).natDegree ∧
      (minpoly k β).natDegree.Prime ∧ (minpoly k β).natDegree ∉ excluded ∧
      ∃ η : K, η ∉ avoidη β ∧ bound < (minpoly k⟮β⟯ η).natDegree ∧
        (minpoly k⟮β⟯ η).natDegree.Prime ∧ (minpoly k⟮β⟯ η).natDegree ∉ excluded ∧
        HasSeparatedCriticalFibres slots h e ℓ β η := by
  classical
  obtain ⟨B, _, hB⟩ := finite_exclusions_for_separated_critical_fibres slots h e ℓ hℓ hlabel
  obtain ⟨β, hβ, hint, hb, hp, hx⟩ :=
    exists_prime_degree_constant_in_algClosed k K bound excluded (B ∪ avoidβ)
  obtain ⟨E, hE⟩ := hB β (fun hm => hβ (Finset.mem_union_left _ hm))
  let : Module.Finite k k⟮β⟯ := IntermediateField.adjoin.finiteDimensional hint
  let : Finite k⟮β⟯ := Module.finite_of_finite k
  obtain ⟨η, hη, _, hb', hp', hx'⟩ :=
    exists_prime_degree_constant_in_algClosed k⟮β⟯ K bound excluded (E ∪ avoidη β)
  exact ⟨β, fun hm => hβ (Finset.mem_union_right _ hm), hb, hp, hx,
    η, fun hm => hη (Finset.mem_union_right _ hm), hb', hp', hx',
    hE η (fun hm => hη (Finset.mem_union_left _ hm))⟩

/-- An actual parameter cover over the chosen branch value has one double
root on label i and no other multiple root across the entire family. -/
theorem HasSeparatedCriticalFibres.branch_fibre {ι : Type*}
    {slots : Finset ℕ} {h : ι → ℕ → K} {e : ι → K} {ℓ : ℕ} {β η : K}
    (hg : HasSeparatedCriticalFibres slots h e ℓ β η) (hℓ : 0 < ℓ) (i : ι) :
    ∃ α r : K, α ≠ 0 ∧ r ≠ 0 ∧
      (parameterFibre slots (h i) β η α (e i) ℓ).rootMultiplicity r = 2 ∧
      ∀ j s, 1 < (parameterFibre slots (h j) β η α (e j) ℓ).rootMultiplicity s →
        i = j ∧ r = s := by
  obtain ⟨r, hr, hcrit⟩ := hg.1 i
  obtain ⟨hα, hmul, hsingle⟩ := hg.2 i r hr hcrit
  refine ⟨_, r, hα, hr, (parameterFibre_rootMultiplicity_nonzero slots (h i) β η _ (e i) ℓ hr).trans hmul, ?_⟩
  intro j s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    have hnot := parameterFibre_not_isRoot_zero slots (h j) β η _ (e j) ℓ hℓ hα
    rw [rootMultiplicity_eq_zero hnot] at hs
    omega
  rw [parameterFibre_rootMultiplicity_nonzero slots (h j) β η _ (e j) ℓ hs0] at hs
  exact hsingle j s hs

end HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
