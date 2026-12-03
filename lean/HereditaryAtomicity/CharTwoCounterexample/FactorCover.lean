import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# The affine algebra of a factorization step

The finite étale factor cover adjoins two coordinates whose product is the input and
whose prescribed powers sum to one. Its integral equations and finiteness
work over an arbitrary commutative base ring.
-/

noncomputable section

namespace HereditaryAtomicity.CharTwoCounterexample.FactorCover

variable {A : Type*} [CommRing A]

/-- The relations in the two-coordinate factor-cover presentation. -/
def relation (f : A) (m n : ℕ) : Fin 2 → MvPolynomial (Fin 2) A :=
  ![MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C f,
    MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n - 1]

/-- The affine ring obtained by one factorization step over the input ring. -/
abbrev Ring (f : A) (m n : ℕ) :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range (relation f m n))

/-- The first coordinate. -/
def B (f : A) (m n : ℕ) : Ring f m n := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The second coordinate. -/
def C (f : A) (m n : ℕ) : Ring f m n := Ideal.Quotient.mk _ (MvPolynomial.X 1)

private theorem relation_zero (f : A) (m n : ℕ) (i : Fin 2) :
    Ideal.Quotient.mk (Ideal.span (Set.range (relation f m n))) (relation f m n i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem mul_coordinates (f : A) (m n : ℕ) :
    B f m n * C f m n = algebraMap A (Ring f m n) f := by
  have h := relation_zero f m n 0
  change Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C f) = 0 at h
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact h

theorem add_powers (f : A) (m n : ℕ) :
    B f m n ^ m + C f m n ^ n = 1 := by
  have h := relation_zero f m n 1
  change Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n - 1) = 0 at h
  rw [map_sub, map_one, map_add, map_pow, map_pow, sub_eq_zero] at h
  exact h

/-- The two coordinates generate the entire quotient algebra. -/
theorem adjoin_coordinates (f : A) (m n : ℕ) :
    Algebra.adjoin A ({B f m n, C f m n} : Set (Ring f m n)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation f m n)))
  have h : q '' Set.range MvPolynomial.X = {B f m n, C f m n} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> simp [q, B, C]
    · rintro (rfl | hx)
      · exact ⟨_, ⟨0, rfl⟩, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨_, ⟨1, rfl⟩, rfl⟩
  rw [← h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
  apply top_unique
  intro x _
  exact Ideal.Quotient.mkₐ_surjective A _ x

/-- A pair of coordinates satisfying both relations defines a specialization. -/
def lift {S : Type*} [CommRing S] [Algebra A S] (f : A) (m n : ℕ) (b c : S)
    (hprod : b * c = algebraMap A S f) (hadd : b ^ m + c ^ n = 1) :
    Ring f m n →ₐ[A] S := by
  let ev : MvPolynomial (Fin 2) A →ₐ[A] S := MvPolynomial.aeval ![b, c]
  apply Ideal.Quotient.liftₐ _ ev
  change Ideal.span _ ≤ RingHom.ker ev.toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change ev (relation f m n i) = 0
  fin_cases i <;> simp [ev, relation, hprod, hadd]

@[simp] theorem lift_B {S : Type*} [CommRing S] [Algebra A S] (f : A) (m n : ℕ)
    (b c : S) (hprod : b * c = algebraMap A S f) (hadd : b ^ m + c ^ n = 1) :
    lift f m n b c hprod hadd (B f m n) = b := by
  change MvPolynomial.aeval ![b, c] (MvPolynomial.X 0) = b
  simp

@[simp] theorem lift_C {S : Type*} [CommRing S] [Algebra A S] (f : A) (m n : ℕ)
    (b c : S) (hprod : b * c = algebraMap A S f) (hadd : b ^ m + c ^ n = 1) :
    lift f m n b c hprod hadd (C f m n) = c := by
  change MvPolynomial.aeval ![b, c] (MvPolynomial.X 1) = c
  simp

/-- Eliminating the second coordinate gives a monic equation of degree
`m + n` for the first coordinate. -/
theorem isIntegral_coordinate_of_relations {S : Type*} [CommRing S] [Algebra A S]
    {f : A} {x y : S} {m n : ℕ} (hm : 0 < m)
    (hprod : x * y = algebraMap A S f) (hadd : x ^ m + y ^ n = 1) :
    IsIntegral A x := by
  open Polynomial in
  refine ⟨X ^ (m + n) + (Polynomial.C (f ^ n) - X ^ n), monic_X_pow_add ?_, ?_⟩
  · apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt Polynomial.degree_C_le
      exact_mod_cast (show 0 < m + n by omega)
    · apply lt_of_le_of_lt (Polynomial.degree_X_pow_le n)
      exact_mod_cast (show n < m + n by omega)
  · rw [← Polynomial.aeval_def]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sub, Polynomial.aeval_C]
    rw [← hprod, mul_pow, pow_add]
    linear_combination x ^ n * hadd

/-- The factorization algebra is module-finite over the original ring. -/
theorem finite (f : A) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Module.Finite A (Ring f m n) := by
  have hB := isIntegral_coordinate_of_relations hm (mul_coordinates f m n) (add_powers f m n)
  have hC := isIntegral_coordinate_of_relations hn
    ((mul_comm _ _).trans (mul_coordinates f m n))
    ((add_comm _ _).trans (add_powers f m n))
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral
    (s := ({B f m n, C f m n} : Set (Ring f m n))) (by simp) (by
      intro x hx
      rcases hx with rfl | hx
      · exact hB
      · simpa only [Set.mem_singleton_iff.mp hx] using hC)
  rw [adjoin_coordinates] at hfin
  exact Module.Finite.of_surjective (Subalgebra.topEquiv.toLinearEquiv.toLinearMap)
    Subalgebra.topEquiv.surjective

section Spanning

variable {D : Type*} [CommRing D] [Algebra A D]

/-- Powers of the coordinates with exponents bounded by the two relations. -/
def powers (b c : D) (m n : ℕ) : Fin (m + 2) ⊕ Fin n → D
  | .inl i => b ^ i.val
  | .inr j => c ^ (j.val + 1)

/-- The two relations reduce the generated algebra to the span of the indicated powers. -/
theorem span_powers (f : A) (b c : D) (m n : ℕ)
    (hbc : b * c = algebraMap A D f) (hrel : b^(m+1) + c^(n+1) = 1)
    (hgen : Algebra.adjoin A ({b,c} : Set D) = ⊤) :
    Submodule.span A (Set.range (powers b c m n)) = ⊤ := by
  let M := Submodule.span A (Set.range (powers b c m n))
  have hb (i : ℕ) (hi : i ≤ m+1) : b^i ∈ M :=
    Submodule.subset_span ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
  have hone : (1 : D) ∈ M := by simpa using hb 0 (by omega)
  have hc (j : ℕ) (hj : j ≤ n) : c^j ∈ M := by
    cases j with
    | zero => simpa using hone
    | succ j => exact Submodule.subset_span ⟨Sum.inr ⟨j, by omega⟩, rfl⟩
  have hcnext : c^(n+1) ∈ M := by
    rw [show c^(n+1) = 1-b^(m+1) by linear_combination hrel]
    exact M.sub_mem hone (hb _ le_rfl)
  have hbnext : b^(m+2) ∈ M := by
    have heq : b^(m+2) = b - f • c^n := by
      rw [Algebra.smul_def, ← hbc]
      linear_combination (norm := ring_nf) b*hrel
    rw [heq]
    exact M.sub_mem (by simpa using hb 1 (by omega)) (M.smul_mem f (hc _ le_rfl))
  have hstable (d : D) (h : ∀ i, d * powers b c m n i ∈ M) :
      ∀ x ∈ M, d * x ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using M.add_mem hx hy
    | smul a x _ hx => simpa [mul_smul_comm] using M.smul_mem a hx
  have hbl : ∀ x ∈ M, b * x ∈ M := by
    apply hstable
    rintro (i|j)
    · change b * b ^ i.val ∈ M
      rw [← pow_succ']
      by_cases hi : i.val ≤ m
      · exact hb _ (by omega)
      · have he : i.val = m+1 := by omega
        simpa [he] using hbnext
    · change b * c ^ (j.val + 1) ∈ M
      rw [pow_succ', ← mul_assoc, hbc, ← Algebra.smul_def]
      exact M.smul_mem f (hc _ (by omega))
  have hcl : ∀ x ∈ M, c * x ∈ M := by
    apply hstable
    rintro (i|j)
    · change c * b ^ i.val ∈ M
      cases h : i.val with
      | zero =>
        simp only [pow_zero, mul_one]
        by_cases hn : n = 0
        · simpa [hn] using hcnext
        · simpa using hc 1 (by omega)
      | succ k =>
        rw [pow_succ', ← mul_assoc, mul_comm c b, hbc, ← Algebra.smul_def]
        exact M.smul_mem f (hb _ (by omega))
    · change c * c ^ (j.val + 1) ∈ M
      rw [← pow_succ']
      by_cases hj : j.val+2 ≤ n
      · exact hc _ hj
      · have he : j.val + 1 + 1 = n+1 := by omega
        simpa [he] using hcnext
  apply top_unique
  intro z hzTop
  clear hzTop
  have hz : z ∈ Algebra.adjoin A ({b,c} : Set D) := by rw [hgen]; trivial
  have hzstable : ∀ x ∈ M, z*x ∈ M := by
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · exact hbl
      · rcases Set.mem_singleton_iff.mp hy with rfl; exact hcl
    | algebraMap a =>
      intro x hx
      simpa [Algebra.smul_def] using M.smul_mem a hx
    | add x y _ _ hx hy =>
      intro w hw
      simpa [add_mul] using M.add_mem (hx w hw) (hy w hw)
    | mul x y _ _ hx hy =>
      intro w hw
      simpa [mul_assoc] using hx _ (hy w hw)
  simpa using hzstable 1 hone

end Spanning

/-- Differentiating the two cover equations determines both coordinate derivatives. -/
theorem coordinate_differentials {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [CharP S 2] (d : Derivation k S S) {b c : S} {m n : ℕ}
    (hm : Odd m) (hn : Odd n) (hrel : b ^ m + c ^ n = 1) :
    d b = c ^ (n - 1) * d (b * c) ∧ d c = b ^ (m - 1) * d (b * c) := by
  have hm' : ((m : ℕ) : S) = 1 :=
    natCast_eq_one_of_odd_of_two_eq_zero hm CharTwo.two_eq_zero
  have hn' : ((n : ℕ) : S) = 1 :=
    natCast_eq_one_of_odd_of_two_eq_zero hn CharTwo.two_eq_zero
  have hdb := congrArg d hrel
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hm', hn', one_mul, Derivation.map_one_eq_zero] at hdb
  have hb : b ^ m = b ^ (m - 1) * b := by
    rw [← pow_succ]
    congr 1
    have := hm.pos
    omega
  have hc : c ^ n = c ^ (n - 1) * c := by
    rw [← pow_succ]
    congr 1
    have := hn.pos
    omega
  rw [hb, hc] at hrel
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hder : b ^ (m-1) * d b = c ^ (n-1) * d c :=
    CharTwo.add_eq_zero.mp hdb
  constructor
  · linear_combination (d b) * -hrel + b * hder
  · linear_combination (d c) * -hrel - c * hder

/-- A nonzero derivative of the product forces both cover coordinates to be nonsquares. -/
theorem coordinates_not_isSquare {k S : Type*} [CommRing k] [CommRing S] [IsDomain S]
    [Algebra k S] [CharP S 2] (d : Derivation k S S) {b c : S} {m n : ℕ}
    (hm : Odd m) (hn : Odd n) (hrel : b ^ m + c ^ n = 1) (hd : d (b*c) ≠ 0) :
    ¬ IsSquare b ∧ ¬ IsSquare c := by
  have hbc : b * c ≠ 0 := by intro h; apply hd; simp [h]
  have hnonzero := mul_ne_zero_iff.mp hbc
  obtain ⟨hb, hc⟩ := coordinate_differentials d hm hn hrel
  have nonsquare (x : S) (hx : d x ≠ 0) : ¬ IsSquare x := by
    rintro ⟨y, rfl⟩
    exact hx (by simp [Derivation.leibniz, CharTwo.add_self_eq_zero])
  exact ⟨nonsquare b (hb ▸ mul_ne_zero (pow_ne_zero _ hnonzero.2) hd),
    nonsquare c (hc ▸ mul_ne_zero (pow_ne_zero _ hnonzero.1) hd)⟩

/-- At a pole of the product the two powers have the same value, and
both coordinates have poles. This holds at every extension of the pole
valuation before uniqueness of that extension is known. -/
theorem pole_values {S Γ : Type*} [CommRing S] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation S Γ) {b c : S} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrel : b ^ m + c ^ n = 1) (hpole : 1 < v (b * c)) :
    1 < v b ∧ 1 < v c ∧ v b ^ (m + n) = v (b * c) ^ n ∧
      v c ^ (m + n) = v (b * c) ^ m := by
  have hboth : ¬ (v b ^ m ≤ 1 ∧ v c ^ n ≤ 1) := by
    rintro ⟨hb, hc⟩
    have hb' := (pow_le_one_iff_of_nonneg (a := v b) zero_le hm.ne').mp hb
    have hc' := (pow_le_one_iff_of_nonneg (a := v c) zero_le hn.ne').mp hc
    exact hpole.not_ge (by rw [map_mul]; simpa using mul_le_mul hb' hc' zero_le zero_le)
  have heq : v (b ^ m) = v (c ^ n) := by
    rcases lt_trichotomy (v (b ^ m)) (v (c ^ n)) with h | h | h
    · have hc := v.map_add_eq_of_lt_right h
      rw [hrel, map_one] at hc
      exact (hboth (by simpa only [← map_pow] using And.intro (h.le.trans hc.ge) hc.ge)).elim
    · exact h
    · have hb := v.map_add_eq_of_lt_left h
      rw [hrel, map_one] at hb
      exact (hboth (by simpa only [← map_pow] using And.intro hb.ge (h.le.trans hb.ge))).elim
  simp only [map_pow] at heq
  have hb : 1 < v b ^ m := lt_of_not_ge fun h => hboth ⟨h, heq ▸ h⟩
  refine ⟨(one_lt_pow_iff_of_nonneg zero_le hm.ne').mp hb,
    (one_lt_pow_iff_of_nonneg zero_le hn.ne').mp (heq ▸ hb), ?_, ?_⟩
  · rw [map_mul, mul_pow, pow_add, heq, mul_comm]
  · rw [map_mul, mul_pow, pow_add, ← heq, mul_comm]

section FreeBasis

variable {D : Type*} [CommRing D] [Algebra A D]

/-- Independence of the power family follows from a comparison algebra of the full degree
over an extension field of the base. -/
theorem linearIndependent_powers_of_comparison {K E : Type*}
    [Field K] [Algebra A K] [FaithfulSMul A K] [CommRing E] [Algebra A E] [Algebra K E]
    [IsScalarTower A K E] (b c : D) (m n : ℕ) (f : K) (φ : D →ₐ[A] E)
    (hbc : φ b * φ c = algebraMap K E f) (hrel : (φ b) ^ (m+1) + (φ c) ^ (n+1) = 1)
    (hgen : Algebra.adjoin K ({φ b, φ c} : Set E) = ⊤)
    (hdim : Module.finrank K E = m + n + 2) :
    LinearIndependent A (powers b c m n) := by
  have hli : LinearIndependent K (powers (φ b) (φ c) m n) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (span_powers f _ _ _ _ hbc hrel hgen).ge (by simp [hdim]; omega)
  apply LinearIndependent.of_comp φ.toLinearMap
  convert hli.restrict_scalars' A using 1
  funext i
  rcases i with i | j <;> simp [Function.comp, powers]

open Polynomial

/-- The monic eliminant of the two factorization relations at a nonzero scalar. -/
def factorEliminant {K : Type*} [Field K] (f : K) (m n : ℕ) : K[X] :=
  X ^ (m+n+2) - X ^ (n+1) + Polynomial.C (f ^ (n+1))

theorem factorEliminant_natDegree {K : Type*} [Field K] (f : K) (m n : ℕ) :
    (factorEliminant f m n).natDegree = m+n+2 := by
  have h1 : (X^(n+1) : K[X]).natDegree < (X^(m+n+2) : K[X]).natDegree := by
    simp only [natDegree_X_pow]
    omega
  have h2 : (X^(m+n+2) - X^(n+1) : K[X]).natDegree = m+n+2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  unfold factorEliminant
  rw [natDegree_add_eq_left_of_natDegree_lt, h2]
  rw [h2, natDegree_C]
  omega

/-- Every geometric point of the old affine scheme lifts through a factorization step,
including the fibre over zero. -/
theorem exists_geometric_coordinates {K : Type*} [Field K] [IsAlgClosed K]
    (f : K) (m n : ℕ) :
    ∃ b c : K, b * c = f ∧ b ^ (m + 1) + c ^ (n + 1) = 1 := by
  by_cases hf : f = 0
  · exact ⟨0, 1, by simp [hf], by simp⟩
  have hdeg : 0 < (factorEliminant f m n).degree := by
    rw [← natDegree_pos_iff_degree_pos, factorEliminant_natDegree]
    omega
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (factorEliminant f m n) hdeg.ne'
  have h : b ^ (m+n+2) - b ^ (n+1) + f ^ (n+1) = 0 := by
    simpa [Polynomial.IsRoot, factorEliminant] using hb
  have hb' : b ≠ 0 := by
    rintro rfl
    simp [hf] at h
  refine ⟨b, f / b, by field_simp, ?_⟩
  rw [div_pow]
  apply (mul_left_cancel₀ (pow_ne_zero (n+1) hb'))
  have hcancel : b ^ (n+1) * (f ^ (n+1) / b ^ (n+1)) = f ^ (n+1) := by field_simp
  rw [mul_add, hcancel, mul_one]
  linear_combination (norm := ring_nf) h

/-- A geometric point of the input ring prolongs to the factorization algebra. -/
theorem exists_lift_geometric_point {K : Type*} [Field K] [IsAlgClosed K]
    (φ : A →+* K) (f : A) (m n : ℕ) :
    ∃ ψ : Ring f (m+1) (n+1) →+* K,
      ψ.comp (algebraMap A (Ring f (m+1) (n+1))) = φ := by
  let := φ.toAlgebra
  obtain ⟨b, c, hbc, hrel⟩ := exists_geometric_coordinates (φ f) m n
  let ψ := lift f (m+1) (n+1) b c hbc hrel
  exact ⟨ψ.toRingHom, RingHom.ext ψ.commutes⟩

/-- Comparison with an algebra in which the eliminant has its universal root. -/
theorem factor_test_model {K : Type*} [Field K] (f : K) (hf : f ≠ 0) (m n : ℕ) :
    let p := factorEliminant f m n
    let b := AdjoinRoot.root p
    ∃ c : AdjoinRoot p, b*c = algebraMap K (AdjoinRoot p) f ∧
      b^(m+1) + c^(n+1) = 1 ∧ Algebra.adjoin K {b,c} = ⊤ ∧
      Module.finrank K (AdjoinRoot p) = m+n+2 := by
  let p := factorEliminant f m n
  let b := AdjoinRoot.root p
  let F := algebraMap K (AdjoinRoot p) f
  have hzero := AdjoinRoot.eval₂_root p
  have h : b^(m+n+2) - b^(n+1) + F^(n+1) = 0 := by
    change Polynomial.eval₂ (AdjoinRoot.of p) b
      (X ^ (m+n+2) - X ^ (n+1) + Polynomial.C (f ^ (n+1))) = 0 at hzero
    dsimp only [F]
    rw [AdjoinRoot.algebraMap_eq]
    simpa only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_pow] using hzero
  have hexp : m+n+2 = (n+1)+(m+1) := by omega
  rw [hexp,pow_add] at h
  have hF : IsUnit F := (isUnit_iff_ne_zero.mpr hf).map (algebraMap K _)
  have hb : IsUnit b := by
    apply isUnit_of_dvd_unit _ (hF.pow (n+1))
    refine ⟨b^n * (1-b^(m+1)), ?_⟩
    linear_combination (norm := ring_nf) h
  obtain ⟨u,hu⟩ := hb
  let c := (↑(u⁻¹) : AdjoinRoot p) * F
  have hbc : b*c = F := by simp [c,← hu,← mul_assoc]
  refine ⟨c,hbc,?_,?_,?_⟩
  · have hpow : b^(n+1) * c^(n+1) = F^(n+1) := by rw [←mul_pow,hbc]
    apply ((show IsUnit b from ⟨u,hu⟩).pow (n+1)).mul_right_inj.mp
    change b ^ (n+1) * (b^(m+1) + c^(n+1)) = b^(n+1) * 1
    linear_combination (norm := ring_nf) h + hpow
  · apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top (f := p)]
    apply Algebra.adjoin_mono
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  · change Module.finrank K (K[X] ⧸ Ideal.span {p}) = _
    rw [finrank_quotient_span_eq_natDegree,factorEliminant_natDegree]

/-- The displayed powers form an actual basis over the original domain, including
at the zero locus of the input function. -/
theorem linearIndependent_powers_of_ne_zero [IsDomain A] (f : A) (hf : f ≠ 0) (m n : ℕ) :
    LinearIndependent A (powers (B f (m+1) (n+1)) (C f (m+1) (n+1)) m n) := by
  let K := FractionRing A
  let α : K := algebraMap A K f
  have hα : α ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hf
  let E := AdjoinRoot (factorEliminant α m n)
  let b : E := AdjoinRoot.root (factorEliminant α m n)
  obtain ⟨c,hbc,hrel,hgen,hdim⟩ := factor_test_model α hα m n
  have hbc' : b*c = algebraMap A E f := by
    rw [IsScalarTower.algebraMap_apply A K E]
    exact hbc
  let φ := lift f (m+1) (n+1) b c hbc' hrel
  let x := B f (m+1) (n+1)
  let y := C f (m+1) (n+1)
  have hx : φ x = b := lift_B ..
  have hy : φ y = c := lift_C ..
  apply linearIndependent_powers_of_comparison x y m n α φ
  · simpa only [hx,hy] using hbc
  · simpa only [hx,hy] using hrel
  · simpa only [hx,hy] using hgen
  · exact hdim

/-- The standard basis of the two-generator quotient over its input domain. -/
noncomputable def basisOfNeZero [IsDomain A] (f : A) (hf : f ≠ 0) (m n : ℕ) :
    Module.Basis (Fin (m+2) ⊕ Fin n) A (Ring f (m+1) (n+1)) :=
  Module.Basis.mk (linearIndependent_powers_of_ne_zero f hf m n)
    (span_powers f _ _ m n (mul_coordinates ..) (add_powers ..) (adjoin_coordinates ..)).ge

end FreeBasis

/-- The normalized orders of the two factors at any place above infinity.
For the finite étale cover the degree is `m + n = 2 * L`. -/
theorem factor_orders {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {b c : K} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrel : b ^ m + c ^ n = 1) {p : ℚ} (hp : p < 0)
    (hprod : v (b * c) = ↑p) :
    v b = ↑((n : ℚ) * p / (m + n)) ∧ v c = ↑((m : ℚ) * p / (m + n)) := by
  have hne : b * c ≠ 0 := v.ne_top_iff.mp (hprod ▸ WithTop.coe_ne_top)
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (left_ne_zero_of_mul hne))
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (right_ne_zero_of_mul hne))
  rw [v.map_mul, ← hu, ← hw, ← WithTop.coe_add, WithTop.coe_inj] at hprod
  have hb : v (b ^ m) = ↑((m : ℚ) * u) := by
    rw [v.map_pow, ← hu, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hc : v (c ^ n) = ↑((n : ℚ) * w) := by
    rw [v.map_pow, ← hw, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hbal : (m : ℚ) * u = (n : ℚ) * w := by
    by_contra h
    have hd : v (b^m) ≠ v (c^n) := by rwa [hb, hc, ne_eq, WithTop.coe_inj]
    have hmin := v.map_add_of_distinct_val hd
    rw [hrel, v.map_one, hb, hc, ← WithTop.coe_min] at hmin
    have he : (0 : ℚ) = min ((m : ℚ) * u) ((n : ℚ) * w) := WithTop.coe_inj.mp hmin
    have hnon := le_min_iff.mp he.le
    have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
    have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
    have hu' : 0 ≤ u := nonneg_of_mul_nonneg_right hnon.1 hm'
    have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right hnon.2 hn'
    linarith
  have hdeg : (m : ℚ) + n ≠ 0 := by positivity
  rw [← hu, ← hw, WithTop.coe_inj, WithTop.coe_inj]
  constructor <;> apply (eq_div_iff hdeg).mpr
  · linear_combination hbal + (n : ℚ) * hprod
  · linear_combination -hbal + (m : ℚ) * hprod

/-- The prime factor of the cover degree survives in the denominator of the
new pole order whenever the old pole order lies strictly between zero and L. -/
theorem coprime_prime_pole_denominator {L H : ℕ} (hp : L.Prime) (hL : 3 < L)
    (hH : 0 < H) (hHL : H < L) : Nat.Coprime ((L+2) * H) L := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have : L ∣ 2 := (Nat.dvd_add_right (dvd_refl L)).mp hd
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hH hHL)).symm

/-- For odd H the full 2L occurs as reduced denominator, including its factor two. -/
theorem coprime_odd_pole_denominator {L H : ℕ} (hp : L.Prime) (hL : 3 < L)
    (hodd : Odd H) (hHL : H < L) : Nat.Coprime ((L+2) * H) (2 * L) := by
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨?_, coprime_prime_pole_denominator hp hL hodd.pos hHL⟩
  apply Nat.coprime_two_right.mpr
  have hoddL := hp.odd_of_ne_two (by omega)
  exact (hoddL.add_even (by decide : Even 2)).mul hodd

/-- Distinct exponents lying less than a reduced denominator apart belong to
different rational order classes, including after independent integral shifts. -/
theorem separated_rational_classes {M : ℕ} {q i j : ℤ} {t : ℚ}
    (hcop : Int.gcd (M : ℤ) q = 1) (ht : (M : ℚ) * t = q)
    (hij : i ≠ j) (hwidth : (i - j).natAbs < M) (a b : ℤ) :
    (a : ℚ) + i * t ≠ b + j * t := by
  intro h
  have hrat : ((i : ℚ) - j) * q = M * ((b : ℚ) - a) := by
    linear_combination (i - j) * -ht + M * h
  have hdiv : (M : ℤ) ∣ (i - j) * q := ⟨b - a, by exact_mod_cast hrat⟩
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_of_dvd_mul_left_of_gcd_one hdiv hcop) (by simpa using hwidth)
  exact hij (sub_eq_zero.mp hzero)

/-- In the additive normalization the value of a sum with distinct finite
summand orders is the minimum, including when some coefficients vanish. -/
theorem addValuation_sum_eq_inf_of_separated {E ι : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) (s : Finset ι) (hs : s.Nonempty) (z : ι → E)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i ≠ 0 → z j ≠ 0 → w (z i) ≠ w (z j)) :
    w (∑ i ∈ s, z i) = s.inf' hs (fun i => w (z i)) := by
  classical
  obtain ⟨j, hj, hmin⟩ := s.exists_mem_eq_inf' hs (fun i => w (z i))
  rw [hmin]
  have hle (i : ι) (hi : i ∈ s) : w (z j) ≤ w (z i) :=
    hmin ▸ s.inf'_le (fun i => w (z i)) hi
  by_cases hz : w (z j) = ⊤
  · exact le_antisymm (hz ▸ le_top) (w.map_le_sum hle)
  apply (AddValuation.toValuation w).map_sum_eq_of_lt hj
  intro i hi
  obtain ⟨hi, hij⟩ := Finset.mem_sdiff.mp hi
  have hne : i ≠ j := fun heq => hij (heq ▸ Finset.mem_singleton_self _)
  change w (z j) < w (z i)
  apply lt_of_le_of_ne (hle i hi)
  intro heq
  exact hsep i hi j hj hne (w.ne_top_iff.mp (heq ▸ hz)) (w.ne_top_iff.mp hz) heq.symm

/-- Signed exponents with finite integer-shifted orders give separated
valuations of every pair of nonzero scalar multiples. -/
theorem separated_weighted_orders {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (u : ι → E) (exponent shift : ι → ℤ) {M : ℕ} {q : ℤ} {t : ℚ}
    (hcop : Int.gcd (M : ℤ) q = 1) (ht : (M : ℚ) * t = q)
    (hinj : Function.Injective exponent)
    (hwidth : ∀ i j, (exponent i - exponent j).natAbs < M)
    (hu : ∀ i, w (u i) = ↑((shift i : ℚ) + exponent i * t)) :
    ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 → w (a • u i) ≠ w (b • u j) := by
  intro i j hij a b ha hb heq
  obtain ⟨d, hd⟩ := hold a ha
  obtain ⟨e, he⟩ := hold b hb
  rw [Algebra.smul_def, Algebra.smul_def, w.map_mul, w.map_mul, hd, he, hu, hu,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at heq
  apply separated_rational_classes hcop ht (fun h => hij (hinj h)) (hwidth i j)
    (d + shift i) (e + shift j)
  push_cast
  simpa only [add_assoc] using heq

/-- When the first classes have odd denominator, translation by a strict
half-integer separates the two classes arising from every corrected pair. -/
theorem separated_half_translate {M : ℕ} {q z : ℤ} {t delta : ℚ}
    (hM : Odd M) (ht : (M : ℚ) * t = q) (hdelta : 2 * delta = 2 * z + 1)
    (a b i j : ℤ) : (a : ℚ) + i * t ≠ (b + j * t) + delta := by
  intro heq
  have hrat : 2 * (M * ((a : ℚ) - b) + (i - j) * q) = M * (2 * z + 1) := by
    linear_combination 2 * M * heq - 2 * (i - j) * ht + M * hdelta
  have hint : 2 * ((M : ℤ) * (a - b) + (i - j) * q) = (M : ℤ) * (2 * z + 1) := by
    exact_mod_cast hrat
  have hoddM : Odd (M : ℤ) := by
    obtain ⟨r, hr⟩ := hM
    exact ⟨(r : ℤ), by exact_mod_cast hr⟩
  have hodd : Odd ((M : ℤ) * (2*z+1)) := hoddM.mul ⟨z, rfl⟩
  obtain ⟨k, hk⟩ := hodd
  omega

/-- At a branch where the new coordinate has full denominator, the actual
basis powers have independent coefficients and attain the least order of
their nonzero terms for every finite coefficient expansion. -/
theorem odd_branch_basis {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (b c : E) (m n : ℕ) {t : ℚ} {d q : ℤ}
    (hbc : w (b * c) = ↑(d : ℚ)) (hb : w b = ↑t)
    (hcop : Int.gcd ((m+n+2 : ℕ) : ℤ) q = 1)
    (ht : ((m+n+2 : ℕ) : ℚ) * t = q) :
    LinearIndependent K (powers b c m n) ∧
    ∀ (s : Finset (Fin (m+2) ⊕ Fin n)) (hs : s.Nonempty) (g : Fin (m+2) ⊕ Fin n → K),
      w (∑ i ∈ s, g i • powers b c m n i) =
      s.inf' hs (fun i => w (g i • powers b c m n i)) := by
  classical
  let signed : Fin (m+2) ⊕ Fin n → ℤ := Sum.elim (fun i => (i.val : ℤ)) (fun j => -(j.val+1 : ℤ))
  let shift : Fin (m+2) ⊕ Fin n → ℤ := Sum.elim (fun _ => 0) (fun j => (j.val+1 : ℤ)*d)
  have hinj : Function.Injective signed := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> simp [signed] at hij ⊢ <;> omega
  have hwidth : ∀ i j, (signed i - signed j).natAbs < m+n+2 := by
    rintro (i|i) (j|j) <;> simp [signed] <;> omega
  have hcne : c ≠ 0 := by
    intro h
    simp [h, w.map_zero] at hbc
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hcne)
  have hc : w c = ↑((d : ℚ) - t) := by
    rw [w.map_mul, hb, ← hs, ← WithTop.coe_add, WithTop.coe_inj] at hbc
    rw [← hs]
    congr 1
    linarith
  have hord : ∀ i, w (powers b c m n i) = ↑((shift i : ℚ) + signed i * t) := by
    rintro (i|i)
    · change w (b ^ i.val) = ↑((shift (.inl i) : ℚ) + signed (.inl i) * t)
      simp [shift, signed, w.map_pow, hb, ← WithTop.coe_nsmul, nsmul_eq_mul]
    · change w (c ^ (i.val + 1)) = ↑((shift (.inr i) : ℚ) + signed (.inr i) * t)
      rw [w.map_pow, hc, ← WithTop.coe_nsmul]
      apply congrArg (fun z : ℚ => (z : WithTop ℚ))
      simp [shift, signed, nsmul_eq_mul]
      ring
  have sep := separated_weighted_orders w hold _ signed shift hcop ht hinj hwidth hord
  have hu (i) : powers b c m n i ≠ 0 :=
    w.ne_top_iff.mp ((hord i).symm ▸ WithTop.coe_ne_top)
  have hmin (s : Finset _) (hs : s.Nonempty) (g : Fin (m+2) ⊕ Fin n → K) :=
    addValuation_sum_eq_inf_of_separated w s hs (fun i => g i • powers b c m n i)
      (fun i _ j _ hij hi hj => sep i j hij _ _
        (fun h => hi (by rw [h, zero_smul])) (fun h => hj (by rw [h, zero_smul])))
  refine ⟨linearIndependent_iff'.mpr ?_, hmin⟩
  intro s g hsum i hi
  by_contra h
  have hle := s.inf'_le (fun j => w (g j • powers b c m n j)) hi
  rw [← hmin s ⟨i, hi⟩ g, hsum, w.map_zero] at hle
  exact w.ne_top_iff.mpr (smul_ne_zero h (hu i)) (top_le_iff.mp hle)

/-- Independence at one branch makes evaluation on the affine quotient injective. -/
theorem lift_injective_of_independent_powers {E : Type*} [CommRing E] [Algebra A E]
    (f : A) (m n : ℕ) (b c : E)
    (hbc : b * c = algebraMap A E f) (hrel : b ^ (m+1) + c ^ (n+1) = 1)
    (hlin : LinearIndependent A (powers b c m n)) :
    Function.Injective (lift f (m+1) (n+1) b c hbc hrel) := by
  let φ := lift f (m+1) (n+1) b c hbc hrel
  apply LinearMap.injective_of_linearIndependent (f := φ.toLinearMap)
    (span_powers f _ _ m n (mul_coordinates ..) (add_powers ..) (adjoin_coordinates ..))
  convert hlin using 1
  funext i
  rcases i with i | i <;> simp [φ, powers]

section BaseChange
open scoped TensorProduct

variable {A' : Type*} [CommRing A'] [Algebra A A']

/-- Two algebra maps out of the factor cover agree if they agree on its coordinates. -/
theorem hom_ext {S : Type*} [CommRing S] [Algebra A S] {f : A} {m n : ℕ}
    {u v : Ring f m n →ₐ[A] S} (hb : u (B f m n) = v (B f m n))
    (hc : u (C f m n) = v (C f m n)) : u = v := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_coordinates f m n)
  intro x hx
  rcases hx with rfl | hx
  · exact hb
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Scalar extension of a factorization cover is the same cover at the image of the input. -/
def baseChangeEquiv (A' : Type*) [CommRing A'] [Algebra A A'] (f : A) (m n : ℕ) :
    A' ⊗[A] Ring f m n ≃ₐ[A'] Ring (algebraMap A A' f) m n := by
  let g := algebraMap A A' f
  let x : Ring g m n := B g m n
  let y : Ring g m n := C g m n
  let u₀ : Ring f m n →ₐ[A] Ring g m n := lift f m n x y
    (by rw [IsScalarTower.algebraMap_apply A A' (Ring g m n)]; exact mul_coordinates g m n)
    (add_powers g m n)
  let u := (AlgHom.liftEquiv A A' (Ring f m n) (Ring g m n)) u₀
  let inc : Ring f m n →ₐ[A] A' ⊗[A] Ring f m n := Algebra.TensorProduct.includeRight
  let v : Ring g m n →ₐ[A'] A' ⊗[A] Ring f m n :=
    lift g m n (inc (B f m n)) (inc (C f m n))
      (by rw [← map_mul, mul_coordinates, inc.commutes]; exact IsScalarTower.algebraMap_apply ..)
      (by calc
        _ = inc (B f m n ^ m) + inc (C f m n ^ n) :=
          congrArg₂ (· + ·) (inc.map_pow _ _).symm (inc.map_pow _ _).symm
        _ = inc (B f m n ^ m + C f m n ^ n) := (inc.map_add _ _).symm
        _ = inc 1 := congrArg inc (add_powers f m n)
        _ = 1 := inc.map_one)
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply hom_ext
    · change u (v (B g m n)) = B g m n
      simp [u, v, u₀, inc, Algebra.TensorProduct.includeRight_apply, x]
    · change u (v (C g m n)) = C g m n
      simp [u, v, u₀, inc, Algebra.TensorProduct.includeRight_apply, y]
  · apply Algebra.TensorProduct.ext_ring
    apply hom_ext (f := f) (m := m) (n := n) (S := A' ⊗[A] Ring f m n)
      (u := ((v.comp u).restrictScalars A).comp inc) (v := inc)
    · change v (u (1 ⊗ₜ[A] B f m n)) = 1 ⊗ₜ[A] B f m n
      simp [u, v, u₀, x, inc, Algebra.TensorProduct.includeRight_apply]
    · change v (u (1 ⊗ₜ[A] C f m n)) = 1 ⊗ₜ[A] C f m n
      simp [u, v, u₀, y, inc, Algebra.TensorProduct.includeRight_apply]

@[simp] theorem baseChangeEquiv_B (f : A) (m n : ℕ) :
    baseChangeEquiv A' f m n (1 ⊗ₜ[A] B f m n) = B (algebraMap A A' f) m n := by
  simp [baseChangeEquiv, AlgEquiv.ofAlgHom_apply]

@[simp] theorem baseChangeEquiv_C (f : A) (m n : ℕ) :
    baseChangeEquiv A' f m n (1 ⊗ₜ[A] C f m n) = C (algebraMap A A' f) m n := by
  simp [baseChangeEquiv, AlgEquiv.ofAlgHom_apply]

end BaseChange

section BaseChangeBasis
open scoped TensorProduct

/-- Transport of the standard monomials by extension of the coefficient ring. -/
private theorem linearIndependent_powers_baseChange (S : Type*) [CommRing S] [Algebra A S]
    [IsDomain A] (f : A) (hf : f ≠ 0) (m n : ℕ)
    (e : S ⊗[A] Ring f (m+1) (n+1) ≃ₐ[S] Ring (algebraMap A S f) (m+1) (n+1))
    (hb : e (1 ⊗ₜ[A] B f (m+1) (n+1)) = B (algebraMap A S f) (m+1) (n+1))
    (hc : e (1 ⊗ₜ[A] C f (m+1) (n+1)) = C (algebraMap A S f) (m+1) (n+1)) :
    LinearIndependent S (powers (B (algebraMap A S f) (m+1) (n+1))
      (C (algebraMap A S f) (m+1) (n+1)) m n) := by
  let b := ((basisOfNeZero f hf m n).baseChange S).map e.toLinearEquiv
  suffices heq : ⇑b = powers (B (algebraMap A S f) (m+1) (n+1))
      (C (algebraMap A S f) (m+1) (n+1)) m n by
    rw [← heq]
    exact b.linearIndependent
  funext i
  simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply, basisOfNeZero,
    Module.Basis.mk_apply, AlgEquiv.toLinearEquiv_apply]
  rcases i with i|i
  · simp only [powers]
    rw [← hb, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  · simp only [powers]
    rw [← hc, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]

/-- Freeness survives specialization even when the input has zero divisors. -/
theorem linearIndependent_powers (f : A) (m n : ℕ) :
    LinearIndependent A (powers (B f (m+1) (n+1)) (C f (m+1) (n+1)) m n) := by
  let : Algebra (Polynomial ℤ) A := (Polynomial.aeval f).toRingHom.toAlgebra
  have heval : algebraMap (Polynomial ℤ) A Polynomial.X = f := Polynomial.aeval_X f
  have hli := linearIndependent_powers_baseChange A (Polynomial.X : Polynomial ℤ)
    Polynomial.X_ne_zero m n (baseChangeEquiv A _ _ _)
    (baseChangeEquiv_B _ _ _) (baseChangeEquiv_C _ _ _)
  rwa [heval] at hli

/-- The cover is free on the displayed coordinate powers for every coefficient ring. -/
noncomputable def basis (f : A) (m n : ℕ) :
    Module.Basis (Fin (m+2) ⊕ Fin n) A (Ring f (m+1) (n+1)) :=
  Module.Basis.mk (linearIndependent_powers f m n)
    (span_powers f _ _ m n (mul_coordinates ..) (add_powers ..) (adjoin_coordinates ..)).ge

@[simp] theorem basis_apply (f : A) (m n : ℕ) (i : Fin (m+2) ⊕ Fin n) :
    basis f m n i = powers (B f (m+1) (n+1)) (C f (m+1) (n+1)) m n i :=
  Module.Basis.mk_apply ..

/-- The degree of the finite free cover is the sum of the two exponents. -/
theorem finrank [Nontrivial A] (f : A) (m n : ℕ) :
    Module.finrank A (Ring f (m+1) (n+1)) = (m+1)+(n+1) := by
  rw [Module.finrank_eq_card_basis (basis f m n)]
  simp
  omega

/-- Every positive-exponent cover is a free module, of the sum of the exponents. -/
theorem free_and_finrank [Nontrivial A] (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Module.Free A (Ring f m n) ∧ Module.finrank A (Ring f m n) = m + n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨Module.Free.of_basis (basis f j k), finrank f j k⟩

end BaseChangeBasis

open MvPolynomial

/-- The square presentation used to calculate the Jacobian. -/
noncomputable def prePresentation (f : A) (m n : ℕ) :
    Algebra.PreSubmersivePresentation A (Ring f m n) (Fin 2) (Fin 2) where
  __ := Algebra.Presentation.naive (v := relation f m n)
  map := id
  map_inj := Function.injective_id

private theorem odd_cast_poly [CharP A 2] {m : ℕ} (hm : Odd m) :
    (m : MvPolynomial (Fin 2) A) = 1 := by
  exact natCast_eq_one_of_odd_of_two_eq_zero hm CharTwo.two_eq_zero

/-- The Jacobian determinant equals one using the second defining relation. -/
theorem jacobian_eq_one [CharP A 2] (f : A) {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    (prePresentation f m n).jacobian = 1 := by
  classical
  let P := prePresentation f m n
  change P.jacobian = 1
  have h0 : P.relation 0 = X 0 * X 1 - MvPolynomial.C f := rfl
  have h1 : P.relation 1 = X 0 ^ m + X 1 ^ n - 1 := rfl
  have hm' : m - 1 + 1 = m := by have := hm.pos; omega
  have hn' : n - 1 + 1 = n := by have := hn.pos; omega
  have hdet : P.jacobiMatrix.det = X 0 ^ m + X 1 ^ n := by
    rw [Matrix.det_fin_two]
    simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, h0, h1]
    change pderiv (0 : Fin 2) (X 0 * X 1 - MvPolynomial.C f) * pderiv 1 (X 0 ^ m + X 1 ^ n - 1) -
      pderiv 0 (X 0 ^ m + X 1 ^ n - 1) * pderiv 1 (X 0 * X 1 - MvPolynomial.C f) = _
    simp [odd_cast_poly hm, odd_cast_poly hn, CharTwo.sub_eq_add,
      ← pow_succ, ← pow_succ', hm', hn', add_comm]
  have hrel := P.toPresentation.aeval_val_relation (1 : Fin 2)
  rw [h1, map_sub, map_one, sub_eq_zero] at hrel
  rw [P.jacobian_eq_jacobiMatrix_det, hdet, P.algebraMap_eq]
  exact hrel

/-- Every odd-exponent step in characteristic two is étale over its input. -/
theorem etale [CharP A 2] (f : A) {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Algebra.Etale A (Ring f m n) := by
  let P : Algebra.SubmersivePresentation A (Ring f m n) (Fin 2) (Fin 2) :=
    { prePresentation f m n with
      jacobian_isUnit := (jacobian_eq_one f hm hn) ▸ isUnit_one }
  let := P.isStandardSmoothOfRelativeDimension (n := 0) (by simp [Algebra.Presentation.dimension])
  infer_instance

end HereditaryAtomicity.CharTwoCounterexample.FactorCover
