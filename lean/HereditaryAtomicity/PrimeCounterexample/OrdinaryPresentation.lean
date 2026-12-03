import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic

/-!
# The affine algebra of a mixed ordinary step

The endpoint `x` and ratio `y` satisfy `xy = e` and
`x^m + y^n + F(y) = w`, where `F` has degree less than `n`.
Over any commutative base, the `m+n` powers `1,y,…,y^n,x,…,x^(m-1)`
span the whole presented algebra. They form a basis over every input domain with
nonzero endpoint, even at the primes containing it. The coefficients can include old functions,
so this applies to the fixed-field curve and to the tagged mixed step of the finite-projection construction.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

open Polynomial

variable {A : Type*} [CommRing A]

/-- The two defining relations of the ordinary step. -/
def relation (e w : A) (F : A[X]) (m n : ℕ) : Fin 2 → MvPolynomial (Fin 2) A :=
  ![MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C e,
    MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n + F.aeval (MvPolynomial.X 1) - MvPolynomial.C w]

/-- The universal ring of an ordinary step. -/
abbrev Ring (e w : A) (F : A[X]) (m n : ℕ) :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range (relation e w F m n))

/-- The next endpoint. -/
def endpoint (e w : A) (F : A[X]) (m n : ℕ) : Ring e w F m n :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The next chain ratio. -/
def ratio (e w : A) (F : A[X]) (m n : ℕ) : Ring e w F m n :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

private theorem relation_zero (e w : A) (F : A[X]) (m n : ℕ) (i : Fin 2) :
    Ideal.Quotient.mk _ (relation e w F m n i) = (0 : Ring e w F m n) :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem mul_coordinates (e w : A) (F : A[X]) (m n : ℕ) :
    endpoint e w F m n * ratio e w F m n = algebraMap A _ e := by
  have h := relation_zero e w F m n 0
  change Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C e) = 0 at h
  rw [map_sub, sub_eq_zero, map_mul] at h
  exact h

theorem coordinate_equation (e w : A) (F : A[X]) (m n : ℕ) :
    endpoint e w F m n ^ m + ratio e w F m n ^ n + F.aeval (ratio e w F m n) =
      algebraMap A _ w := by
  let q := Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation e w F m n)))
  have h := relation_zero e w F m n 1
  change q (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n +
    F.aeval (MvPolynomial.X 1) - MvPolynomial.C w) = 0 at h
  rw [map_sub, sub_eq_zero, map_add, map_add, map_pow, map_pow, ← aeval_algHom_apply] at h
  exact h

theorem adjoin_coordinates (e w : A) (F : A[X]) (m n : ℕ) :
    Algebra.adjoin A ({endpoint e w F m n, ratio e w F m n} : Set (Ring e w F m n)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation e w F m n)))
  have h : q '' Set.range MvPolynomial.X = {endpoint e w F m n, ratio e w F m n} := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> simp [endpoint, ratio, q]
    · rintro (rfl | ha)
      · exact ⟨_, ⟨0, rfl⟩, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact ⟨_, ⟨1, rfl⟩, rfl⟩
  rw [← h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
  exact top_unique fun a _ => Ideal.Quotient.mkₐ_surjective A _ a

variable {D : Type*} [CommRing D] [Algebra A D]

/-- Specialize both coordinates to a solution over the input ring. -/
def lift (e w : A) (F : A[X]) (m n : ℕ) (x y : D)
    (hxy : x * y = algebraMap A D e)
    (hrel : x ^ m + y ^ n + F.aeval y = algebraMap A D w) :
    Ring e w F m n →ₐ[A] D := by
  let ev : MvPolynomial (Fin 2) A →ₐ[A] D := MvPolynomial.aeval ![x,y]
  apply Ideal.Quotient.liftₐ _ ev
  change Ideal.span _ ≤ RingHom.ker ev.toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change ev (relation e w F m n i) = 0
  fin_cases i <;> simp [relation, ev, ← aeval_algHom_apply, hxy, hrel]

@[simp] theorem lift_endpoint (e w : A) (F : A[X]) (m n : ℕ) (x y : D)
    (hxy : x * y = algebraMap A D e) (hrel : x ^ m + y ^ n + F.aeval y = algebraMap A D w) :
    lift e w F m n x y hxy hrel (endpoint e w F m n) = x := by
  change MvPolynomial.aeval (R := A) ![x,y] (MvPolynomial.X 0) = x
  simp

@[simp] theorem lift_ratio (e w : A) (F : A[X]) (m n : ℕ) (x y : D)
    (hxy : x * y = algebraMap A D e) (hrel : x ^ m + y ^ n + F.aeval y = algebraMap A D w) :
    lift e w F m n x y hxy hrel (ratio e w F m n) = y := by
  change MvPolynomial.aeval (R := A) ![x,y] (MvPolynomial.X 1) = y
  simp

/-- The powers in the signed basis, with the constant in the first summand. -/
def signedPowers (x y : D) (m n : ℕ) : Fin (n + 1) ⊕ Fin (m - 1) → D
  | .inl i => y ^ i.val
  | .inr j => x ^ (j.val + 1)

/-- Bounded powers already span in every algebra generated by a solution
of the two ordinary-step relations. -/
theorem span_signedPowers (e w : A) (F : A[X]) (x y : D) {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (hxy : x * y = algebraMap A D e)
    (hrel : x ^ m + y ^ n + F.aeval y = algebraMap A D w)
    (hgen : Algebra.adjoin A ({x,y} : Set D) = ⊤) :
    Submodule.span A (Set.range (signedPowers x y m n)) = ⊤ := by
  let V := Submodule.span A (Set.range (signedPowers x y m n))
  have hy (i : ℕ) (hi : i ≤ n) : y ^ i ∈ V :=
    Submodule.subset_span ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
  have hone : (1 : D) ∈ V := by simpa using hy 0 (by omega)
  have hx (j : ℕ) (hj : j < m) : x ^ j ∈ V := by
    cases j with
    | zero => simpa using hone
    | succ j => exact Submodule.subset_span ⟨Sum.inr ⟨j, by omega⟩, rfl⟩
  have hf : F.aeval y ∈ V := by
    rw [aeval_eq_sum_range' hF]
    exact V.sum_mem fun i hi => V.smul_mem _ (hy _ (Finset.mem_range.mp hi).le)
  have hyf : y * F.aeval y ∈ V := by
    rw [aeval_eq_sum_range' hF, Finset.mul_sum]
    apply V.sum_mem
    intro i hi
    rw [mul_smul_comm, ← pow_succ']
    exact V.smul_mem _ (hy _ (Finset.mem_range.mp hi))
  have hxlast : x ^ m ∈ V := by
    rw [show x ^ m = w • (1 : D) - y ^ n - F.aeval y by
      rw [Algebra.smul_def, mul_one]; linear_combination hrel]
    exact V.sub_mem (V.sub_mem (V.smul_mem w hone) (hy n le_rfl)) hf
  have hcross : y * x ^ m = e • x ^ (m - 1) := by
    conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
    rw [← mul_assoc, mul_comm y x, hxy, Algebra.smul_def]
  have hylast : y ^ (n + 1) ∈ V := by
    rw [show y ^ (n+1) = w • y - e • x ^ (m-1) - y * F.aeval y by
      rw [← hcross, Algebra.smul_def, pow_succ']; linear_combination y * hrel]
    exact V.sub_mem (V.sub_mem (V.smul_mem _ (by simpa using hy 1 (by omega)))
      (V.smul_mem _ (hx _ (by omega)))) hyf
  have stable (z : D) (hg : ∀ i, z * signedPowers x y m n i ∈ V) :
      ∀ a ∈ V, z * a ∈ V := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hg i
    | zero => simp
    | add a b _ _ ha hb => simpa [mul_add] using V.add_mem ha hb
    | smul r a _ ha => simpa [mul_smul_comm] using V.smul_mem r ha
  have mul_x : ∀ a ∈ V, x * a ∈ V := by
    apply stable
    rintro (i|j)
    · change x * y ^ i.val ∈ V
      cases h : i.val with
      | zero =>
        simp only [pow_zero, mul_one]
        by_cases hm1 : m = 1
        · simpa [hm1] using hxlast
        · simpa using hx 1 (by omega)
      | succ k =>
        rw [pow_succ', ← mul_assoc, hxy, ← Algebra.smul_def]
        exact V.smul_mem _ (hy _ (by omega))
    · change x * x ^ (j.val + 1) ∈ V
      rw [← pow_succ']
      by_cases hj : j.val + 1 + 1 < m
      · exact hx _ hj
      · simpa [show j.val + 1 + 1 = m by omega] using hxlast
  have mul_y : ∀ a ∈ V, y * a ∈ V := by
    apply stable
    rintro (i|j)
    · change y * y ^ i.val ∈ V
      rw [← pow_succ']
      by_cases hi : i.val + 1 ≤ n
      · exact hy _ hi
      · simpa [show i.val = n by omega] using hylast
    · change y * x ^ (j.val + 1) ∈ V
      rw [pow_succ', ← mul_assoc, mul_comm y x, hxy, ← Algebra.smul_def]
      exact V.smul_mem _ (hx _ (by omega))
  apply top_unique
  intro a haTop
  clear haTop
  have ha : a ∈ Algebra.adjoin A ({x,y} : Set D) := by rw [hgen]; trivial
  have ha' : ∀ b ∈ V, a * b ∈ V := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · exact mul_x
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact mul_y
    | algebraMap r => exact fun b hb => by simpa [Algebra.smul_def] using V.smul_mem r hb
    | add a c _ _ ha hc => exact fun b hb => by simpa [add_mul] using V.add_mem (ha b hb) (hc b hb)
    | mul a c _ _ ha hc => exact fun b hb => by simpa [mul_assoc] using ha _ (hc b hb)
  simpa using ha' 1 hone

/-- An ordinary step is module-finite, without a domain hypothesis. -/
theorem finite (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n) :
    Module.Finite A (Ring e w F m n) := by
  apply Module.Finite.of_fg_top
  rw [← span_signedPowers e w F _ _ hm hF (mul_coordinates ..)
    (coordinate_equation ..) (adjoin_coordinates ..)]
  exact Submodule.fg_span (Set.finite_range _)

/-- Both coordinates and every affine function in the ordinary step are integral. -/
theorem integral (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (a : Ring e w F m n) : IsIntegral A a := by
  have := finite e w F hm hF
  exact Algebra.IsIntegral.isIntegral a

/-- The monic polynomial obtained by multiplying the ordinary relation by the
`m`th power of the ratio and using `xy=e`. -/
def ratioEliminant {A : Type*} [CommRing A] (e w : A) (F : A[X]) (m n : ℕ) : A[X] :=
  X ^ (m + n) + X ^ m * (F - C w) + C (e ^ m)

theorem isMonicOfDegree_ratioEliminant {A : Type*} [CommRing A] [Nontrivial A]
    (e w : A) (F : A[X]) {m n : ℕ} (hF : F.natDegree < n) :
    (ratioEliminant e w F m n).IsMonicOfDegree (m + n) := by
  have hw : (F - C w).natDegree < n :=
    (natDegree_sub_le F _).trans_lt (max_lt hF (by simpa using (show 0 < n by omega)))
  have hprod : (X ^ m * (F - C w)).natDegree < m + n := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    omega
  unfold ratioEliminant
  exact ((isMonicOfDegree_X_pow A _).add_right hprod).add_right (by
    rw [natDegree_C]
    omega)

/-- The ordinary relations give the ratio eliminant without inverting either coordinate. -/
theorem aeval_ratioEliminant (e w : A) (F : A[X]) {m n : ℕ} {x y : D}
    (hxy : x * y = algebraMap A D e)
    (hrel : x ^ m + y ^ n + F.aeval y = algebraMap A D w) :
    (ratioEliminant e w F m n).aeval y = 0 := by
  simp only [ratioEliminant, map_add, map_mul, map_pow, aeval_X, aeval_C, map_sub]
  rw [← hxy, mul_pow, pow_add]
  linear_combination y ^ m * hrel

@[simp] theorem coeff_zero_ratioEliminant (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) :
    (ratioEliminant e w F m n).coeff 0 = e ^ m := by
  rw [coeff_zero_eq_aeval_zero]
  simp only [ratioEliminant, map_add, map_mul, map_pow, aeval_X, aeval_C, map_sub,
    zero_pow hm.ne', zero_pow (show m+n ≠ 0 by omega), zero_mul, zero_add, Algebra.algebraMap_self_apply]

/-- Over a field with nonzero endpoint, the universal root of the
ratio eliminant is a unit. Its inverse supplies the other coordinate and
the resulting comparison algebra has the full expected dimension. -/
theorem exists_comparison_endpoint {K : Type*} [Field K] (e w : K) (F : K[X])
    (m n : ℕ) (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n) :
    let P := ratioEliminant e w F m n
    let y := AdjoinRoot.root P
    ∃ x : AdjoinRoot P, x * y = algebraMap K _ e ∧
      x ^ m + y ^ n + F.aeval y = algebraMap K _ w ∧
      Algebra.adjoin K ({x, y} : Set (AdjoinRoot P)) = ⊤ ∧
      Module.finrank K (AdjoinRoot P) = m + n := by
  let P := ratioEliminant e w F m n
  let y := AdjoinRoot.root P
  let a := algebraMap K (AdjoinRoot P) e
  let v := algebraMap K (AdjoinRoot P) w
  have hzero : y ^ (m + n) + y ^ m * (F.aeval y - v) + a ^ m = 0 := by
    have h := AdjoinRoot.eval₂_root P
    change P.eval₂ (algebraMap K _) y = 0 at h
    rw [← Polynomial.aeval_def] at h
    change aeval y (X ^ (m+n) + X ^ m * (F - C w) + C (e ^ m)) = 0 at h
    simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_sub] using h
  have ha : IsUnit a := (isUnit_iff_ne_zero.mpr he).map (algebraMap K _)
  have hy : IsUnit y := by
    apply isUnit_of_dvd_unit _ (ha.pow m)
    use - (y ^ (m-1) * (y ^ n + F.aeval y - v))
    have hex : m = m-1 + 1 := by omega
    rw [pow_add] at hzero
    have hpow : y ^ m = y * y ^ (m-1) := by
      nth_rw 1 [hex]
      rw [pow_succ']
    rw [hpow] at hzero
    linear_combination hzero
  obtain ⟨u, hu⟩ := hy
  let x := a * ↑u⁻¹
  have hxy : x * y = a := by simp [x, ← hu, mul_assoc]
  refine ⟨x, hxy, ?_, ?_, ?_⟩
  · have hpow : x ^ m * y ^ m = a ^ m := by rw [← mul_pow, hxy]
    apply ((show IsUnit y from ⟨u, hu⟩).pow m).mul_right_inj.mp
    change y ^ m * (x ^ m + y ^ n + F.aeval y) = y ^ m * v
    rw [pow_add] at hzero
    linear_combination hzero + hpow
  · apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top (f := P)]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  · change Module.finrank K (K[X] ⧸ Ideal.span {P}) = _
    rw [finrank_quotient_span_eq_natDegree]
    exact (isMonicOfDegree_ratioEliminant e w F hF).natDegree_eq

/-- Over a domain, the mixed powers are independent whenever the old endpoint
is nonzero. The local statement at any zero of the endpoint follows by base
change of the resulting free module. -/
theorem linearIndependent_signedPowers {A : Type*} [CommRing A] [IsDomain A]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m)
    (hF : F.natDegree < n) :
    LinearIndependent A (signedPowers (endpoint e w F m n) (ratio e w F m n) m n) := by
  let K := FractionRing A
  let a := algebraMap A K e
  let v := algebraMap A K w
  let G := F.map (algebraMap A K)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr he
  have hG : G.natDegree < n := natDegree_map_le.trans_lt hF
  let P := ratioEliminant a v G m n
  let E := AdjoinRoot P
  let y := AdjoinRoot.root P
  obtain ⟨x, hxy, hrel, hgen, hdim⟩ := exists_comparison_endpoint a v G m n ha hm hG
  have hxyA : x * y = algebraMap A E e := by
    rw [IsScalarTower.algebraMap_apply A K E]
    exact hxy
  have hrelA : x ^ m + y ^ n + F.aeval y = algebraMap A E w := by
    rw [IsScalarTower.algebraMap_apply A K E, ← aeval_map_algebraMap K y F]
    exact hrel
  let φ := lift e w F m n x y hxyA hrelA
  have hli : LinearIndependent K (signedPowers x y m n) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (span_signedPowers a v G x y hm hG hxy hrel hgen).ge (by simp [hdim]; omega)
  apply LinearIndependent.of_comp φ.toLinearMap
  convert hli.restrict_scalars' A using 1
  funext i
  rcases i with i | j <;> simp [Function.comp, signedPowers, φ]

/-- The finite free basis of the ordinary presentation over the entire
input domain, including where the endpoint vanishes. -/
def signedBasis {A : Type*} [CommRing A] [IsDomain A] (e w : A) (F : A[X])
    {m n : ℕ} (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n) :
    Module.Basis (Fin (n + 1) ⊕ Fin (m - 1)) A (Ring e w F m n) :=
  Module.Basis.mk (linearIndependent_signedPowers e w F he hm hF)
    (span_signedPowers e w F _ _ hm hF (mul_coordinates ..) (coordinate_equation ..)
      (adjoin_coordinates ..)).ge

section Fibres

variable {k : Type*} [Field k] [Algebra A k] [IsAlgClosed k]

/-- Over a geometric point at which the old endpoint vanishes, the zero-ratio
sheet exists in every characteristic. -/
theorem exists_ratio_zero_lift (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (he : algebraMap A k e = 0) :
    ∃ φ : Ring e w F m n →ₐ[A] k, φ (ratio e w F m n) = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A k (w - F.coeff 0)) hm
  have hrel : x ^ m + (0 : k) ^ n + F.aeval (0 : k) = algebraMap A k w := by
    rw [hx, zero_pow hn.ne', ← coeff_zero_eq_aeval_zero', map_sub]
    ring
  exact ⟨lift e w F m n x 0 (by simp [he]) hrel, by simp⟩

/-- If the old endpoint vanishes and the specialized lower terms differ from
the transverse term, the new endpoint can vanish with nonzero ratio.
The fixed generator slots supply this hypothesis in the mixed tower. -/
theorem exists_endpoint_zero_lift (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (he : algebraMap A k e = 0)
    (hdiff : F.map (algebraMap A k) ≠ C (algebraMap A k w)) :
    ∃ φ : Ring e w F m n →ₐ[A] k,
      φ (endpoint e w F m n) = 0 ∧ φ (ratio e w F m n) ≠ 0 := by
  let Q := F.map (algebraMap A k) - C (algebraMap A k w)
  let P := (X : k[X]) ^ n + Q
  have hQ : Q.natDegree < n := (natDegree_sub_C (p := F.map (algebraMap A k))) ▸
    (Polynomial.natDegree_map_le.trans_lt hF)
  have hdeg : Q.degree < n := (degree_le_natDegree.trans_lt (by exact_mod_cast hQ))
  have hmon : P.Monic := monic_X_pow_add hdeg
  have hPn : P.natDegree = n := by
    rw [show P = X ^ n + Q by rfl, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hQ
  have hroot : ∃ t ∈ P.roots, t ≠ 0 := by
    by_contra! hall
    have hs := IsAlgClosed.splits P
    have hP := hs.eq_prod_roots_of_monic hmon
    have hr : P.roots = Multiset.replicate n (0 : k) := by
      rw [← hPn, hs.natDegree_eq_card_roots]
      exact Multiset.eq_replicate_card.mpr hall
    rw [hr] at hP
    have hpure : (X : k[X]) ^ n + Q = X ^ n := by simpa [P] using hP
    exact hdiff (sub_eq_zero.mp (add_eq_left.mp hpure))
  obtain ⟨y, hy, hy0⟩ := hroot
  have hv := (mem_roots hmon.ne_zero).mp hy
  change P.eval y = 0 at hv
  simp only [P, Q, eval_add, eval_pow, eval_X, eval_sub, eval_C, eval_map_algebraMap] at hv
  have hrel : (0 : k) ^ m + y ^ n + F.aeval y = algebraMap A k w := by
    rw [zero_pow hm.ne', zero_add]
    linear_combination hv
  exact ⟨lift e w F m n 0 y (by simp [he]) hrel, by simp, by simpa using hy0⟩

end Fibres

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
