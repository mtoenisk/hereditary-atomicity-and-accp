import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
import HereditaryAtomicity.PrimeCounterexample.MixedProjection
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Finite mixed projections for torsion endpoints

Choose one root of H₀ in the common algebraically closed ambient field,
then divide it by each ratio. The resulting compatible roots need not
belong to any affine stage. They supply the ordinary mixed pole equations
in arbitrary-rank valuation groups; integrality is tested on the original
marked affine coordinates.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection

open Polynomial IdealEndpointGluing MixedProjection
open scoped Polynomial
variable {K : Type*} [Field K]

/-- The polynomial equation for H at the preceding stage yields exactly
the ordinary cone equation for the next principal-power generator. -/
theorem marked_equation {H H' W y : K} {F : K[X]} {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : m=ℓ*q) (hH : H = H'*y^ℓ)
    (he : aeval y (eliminant H W F m n q) = 0) :
    H'^q + y^n + aeval y F = W := by
  simp only [eliminant,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C] at he
  change y^(m+n) + y^m * (aeval y F - W) + H^q = 0 at he
  rw [hH,mul_pow,← pow_mul,← hm,pow_add] at he
  apply mul_left_cancel₀ (pow_ne_zero m hy)
  linear_combination he

/-- A compatible sequence of roots on any finite prefix, constructed in
the ambient field and never adjoined to the affine ring. -/
theorem compatible_roots [IsAlgClosed K] (H y : ℕ → K) {ℓ N : ℕ} (hℓ : 0<ℓ)
    (hy : ∀ i<N, y i ≠ 0) (hrec : ∀ i<N, H i = H (i+1)*(y i)^ℓ) :
    ∃ e : ℕ → K, (∀ i≤N, (e i)^ℓ = H i) ∧ ∀ i<N, e i = e (i+1)*y i := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (H 0) hℓ
  let e : ℕ → K := fun i => z / ∏ j ∈ Finset.range i, y j
  have he (i : ℕ) (hi : i<N) : e i = e (i+1)*y i := by
    simp only [e,Finset.prod_range_succ,← div_div,div_mul_cancel₀ _ (hy _ hi)]
  refine ⟨e,?_,he⟩
  intro i hi
  induction i with
  | zero => simpa [e] using hz
  | succ i ih =>
    have hi' : i<N := by omega
    have hh := ih hi'.le
    rw [he i hi',mul_pow,hrec i hi'] at hh
    exact mul_right_cancel₀ (pow_ne_zero ℓ (hy i hi')) hh

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- All arithmetic inputs are stated before extracting roots. -/
structure MarkedStep (v : Valuation K Γ) (H' y form : K) (U : Γ) (ℓ N m : ℕ) where
  n : ℕ
  q : ℕ
  multiple : m=ℓ*q
  coefficientDegree : ℕ
  slotMax : ℕ
  slots : Finset ℕ
  coeff : ℕ → K
  equation : H'^q + y^n + ∑ i ∈ slots, coeff i*y^i = form^N
  coefficient_bound : ∀ i ∈ slots, (v (coeff i))^ℓ ≤ max (v (H'*y^ℓ)) (U^ℓ)^coefficientDegree
  slot_bound : ∀ i ∈ slots, i ≤ slotMax
  coefficientDegree_lt : coefficientDegree<N
  coefficientDegree_le : 4*coefficientDegree≤m
  slotMax_lt : 2*slotMax<m
  transverseDegree_le : N≤m
  ratioDegree_le : m≤n

/-- Passing to the compatible roots on a finite prefix recovers the mixed
projection test, with the original value group. -/
def MarkedStep.ordinary {v : Valuation K Γ} {H' e x y form : K} {U : Γ} {ℓ N m : ℕ}
    (T : MarkedStep v H' y form U ℓ N m) (hℓ : 0<ℓ) (hx : x^ℓ=H') (he : e=x*y) :
    OrdinaryValueStep v e x y form U N m where
  n := T.n
  coefficientDegree := T.coefficientDegree
  slotMax := T.slotMax
  slots := T.slots
  coeff := T.coeff
  endpoint := he
  equation := by
    have hpow : x^m = H'^T.q := calc
      x^m = x^(ℓ*T.q) := congrArg (fun a : ℕ => x^a) T.multiple
      _ = H'^T.q := by rw [pow_mul, hx]
    rw [hpow]
    exact T.equation
  coefficient_bound i hi := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le hℓ.ne').mp
    have h := T.coefficient_bound i hi
    rw [pow_right_comm,show max (v e) U ^ ℓ = max ((v e)^ℓ) (U^ℓ) from
      by
        rcases le_total (v e) U with h | h
        · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ zero_le h ℓ)]
        · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ zero_le h ℓ)]]
    have heval : (v e)^ℓ = v (H' * y^ℓ) := by
      rw [← map_pow, he, mul_pow, hx]
    rwa [heval]
  slot_bound := T.slot_bound
  coefficientDegree_lt := T.coefficientDegree_lt
  coefficientDegree_le := T.coefficientDegree_le
  slotMax_lt := T.slotMax_lt
  transverseDegree_le := T.transverseDegree_le
  ratioDegree_le := T.ratioDegree_le

variable {k : Type*} [Field k] [Algebra k K] [IsAlgClosed K]

/-- The marked affine stage is finite over every s+1 disjoint weighted
blocks; the roots used to test poles stay in the ambient field. -/
theorem finite_marked_projection {s length ℓ : ℕ} (hℓ : 0<ℓ)
    (A : Subalgebra k K) [Algebra.FiniteType k A] (u : Fin s → A) (θ : ℕ → k)
    (hθ : Set.InjOn θ (Finset.range length)) (H y : ℕ → A) (N m : ℕ → ℕ)
    (hy : ∀ i<length, y i ≠ 0) (hrec : ∀ i<length, H i = H (i+1)*(y i)^ℓ)
    (hstage : ∀ i<length, Algebra.IsIntegral (Algebra.adjoin k (insert (H i) (Set.range u))) A)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) →
      (∃ x : A, (x : K) ∉ W) → ∀ i<length, MarkedStep W.valuation (H (i+1) : K) (y i : K)
        (transverseForm (algebraMap k K) (θ i) (fun j => (u j : K)))
        (transverseMaximum W.valuation (fun j => (u j : K))) ℓ (N i) (m i))
    (hslope : ∀ i, i+1<length → m i*N (i+1)*4 ≤ N i*m (i+1))
    (B : Fin (s+1) → Finset ℕ) (hB : ∀ b, B b ⊆ Finset.range length)
    (hne : ∀ b, (B b).Nonempty) (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (weight : Fin (s+1) → ℕ → ℕ) (hw : ∀ b, ∀ i ∈ B b, 0<weight b i)
    (scalar : Fin (s+1) → k) (hscalar : ∀ b, scalar b ≠ 0) :
    Module.Finite (Algebra.adjoin k (Set.range (weightedBlock A y B weight scalar))) A := by
  classical
  obtain ⟨e,heq,he⟩ := compatible_roots (fun i => (H i : K)) (fun i => (y i : K)) hℓ
    (fun i hi h => hy i hi (Subtype.ext h))
    (fun i hi => congrArg (fun z : A => (z : K)) (hrec i hi))
  apply finite_over_blocks_of_valuation_detection
  intro W hk hmiss
  let U := transverseMaximum W.valuation (fun j => (u j : K))
  have hu (j : Fin s) : W.valuation (u j : K) ≤ U := le_transverseMaximum W.valuation _ j
  have hver (h : U=1) (i : ℕ) (hi : i<length) : 1<W.valuation (e i) := by
    by_contra! hold
    obtain ⟨z,hz⟩ := hmiss
    apply hz
    apply stage_mem_of_integral_coordinates A _ (hstage i hi) W hk _ z
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | ⟨j,rfl⟩
    · apply (W.valuation_le_one_iff _).mp
      rw [← heq i hi.le,map_pow]
      exact pow_le_one₀ zero_le hold
    · exact (W.valuation_le_one_iff _).mp ((hu j).trans_eq h)
  obtain ⟨b,hb⟩ := mixed_blocks_detect_pole (algebraMap k K) W.valuation
    (fun c => (W.valuation_le_one_iff _).mpr (hk c)) (fun j => (u j : K)) θ hθ e
    (fun i => (y i : K)) N m U (le_max_left _ _) hu (transverseMaximum_attained _ _) hver
    (fun i hi => (step W hk hmiss i hi).ordinary hℓ (heq _ hi) (he i hi))
    hslope B hB hne hd weight hw scalar hscalar
  refine ⟨b,fun H => hb.not_ge ?_⟩
  simpa [weightedBlock,SubmonoidClass.coe_finsetProd] using (W.valuation_le_one_iff _).mpr H

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection
