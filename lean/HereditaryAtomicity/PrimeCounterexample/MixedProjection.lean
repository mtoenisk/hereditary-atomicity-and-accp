import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis


/-!
# Transverse projections in a mixed affine tower

The valuation used to test finiteness can have arbitrary rank. In
multiplicative notation a pole has value greater than one. The transverse
argument takes place in one finite stage and uses only its parameters.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedProjection

open scoped BigOperators Matrix

variable {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- The transverse form has coefficient list 1, θ, …, θ^(s−1). -/
def transverseForm {s : ℕ} (f : k →+* K) (θ : k) (u : Fin s → K) : K :=
  ∑ j : Fin s, f (θ ^ (j : ℕ)) * u j


/-- A valuation ring containing a field of constants is trivial on its
nonzero elements. -/
theorem value_of_nonzero_constant (f : k →+* K) (v : Valuation K Γ)
    (hconst : ∀ c : k, v (f c) ≤ 1) {c : k} (hc : c ≠ 0) : v (f c) = 1 := by
  apply le_antisymm (hconst c)
  calc
    1 = v (f c) * v (f c⁻¹) := by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc]; simp
    _ ≤ v (f c) := mul_le_of_le_one_right zero_le (hconst _)

/-- Every one of the transverse linear forms has value at most the common
upper bound on the coordinates. -/
theorem transverseForm_le {s : ℕ} (f : k →+* K) (v : Valuation K Γ)
    (hconst : ∀ c : k, v (f c) ≤ 1) (θ : k) (u : Fin s → K) (U : Γ)
    (hu : ∀ j, v (u j) ≤ U) : v (transverseForm f θ u) ≤ U := by
  unfold transverseForm
  apply v.map_sum_le
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hconst _)).trans (hu j)

/-- Inverting the Vandermonde matrix over the constants recovers a coordinate
of large value from any full set of independent transverse forms. -/
theorem exists_large_transverseForm {s : ℕ} (f : k →+* K) (v : Valuation K Γ)
    (hconst : ∀ c : k, v (f c) ≤ 1) (θ : Fin s → k) (hθ : Function.Injective θ)
    (u : Fin s → K) {U : Γ} (hU : 0 < U) (hu : ∃ j, U ≤ v (u j)) :
    ∃ i, U ≤ v (transverseForm f (θ i) u) := by
  classical
  let A := Matrix.vandermonde θ
  have hinv : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hθ)
  have hrec : A⁻¹.map f *ᵥ (A.map f *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul A hinv,
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.one_mulVec]
  obtain ⟨j, hj⟩ := hu
  by_contra! hsmall
  have hbound : v ((A⁻¹.map f *ᵥ (A.map f *ᵥ u)) j) < U := by
    change v (∑ i : Fin s, f (A⁻¹ j i) * (A.map f *ᵥ u) i) < U
    apply v.map_sum_lt' hU
    intro i _
    rw [map_mul]
    calc
      _ ≤ 1 * v ((A.map f *ᵥ u) i) := mul_le_mul_of_nonneg_right (hconst _) zero_le
      _ < U := by simpa [A, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, transverseForm] using hsmall i
  rw [hrec] at hbound
  exact hj.not_gt hbound

/-- For s transverse coordinates there are strictly fewer than s exceptional
indices at a valuation with a transverse pole. Distinct parameters are needed
only on the finite set being tested. -/
theorem exceptional_transverse_card_lt {s : ℕ} (f : k →+* K) (v : Valuation K Γ)
    (hconst : ∀ c : k, v (f c) ≤ 1) (θ : ℕ → k) (u : Fin s → K) {U : Γ}
    (hU : 0 < U) (hu : ∃ j, U ≤ v (u j)) (T : Finset ℕ)
    (hθ : Set.InjOn θ T) :
    (T.filter (fun i => v (transverseForm f (θ i) u) < U)).card < s := by
  classical
  let bad := T.filter (fun i => v (transverseForm f (θ i) u) < U)
  by_contra! hcard
  let idx : Fin s ↪ ℕ := (Fin.castLEEmb hcard).trans (bad.orderEmbOfFin rfl).toEmbedding
  have hidx (i : Fin s) : idx i ∈ bad := bad.orderEmbOfFin_mem rfl _
  have hparam : Function.Injective (θ ∘ idx) := fun a b heq => idx.injective
    (hθ (Finset.mem_filter.mp (hidx a)).1 (Finset.mem_filter.mp (hidx b)).1 heq)
  obtain ⟨i, hi⟩ := exists_large_transverseForm f v hconst (θ ∘ idx) hparam u hU hu
  exact hi.not_gt (Finset.mem_filter.mp (hidx i)).2



/-- In the cone from the ordinary equation, once the lower terms are strictly
smaller, the two leading terms have equal value. The ratio is polar and the
new endpoint retains at least half the old pole size, in multiplicative form. -/
theorem leading_terms_force_pole (v : Valuation K Γ) {x y tail : K} {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hrel : x ^ m + y ^ n = tail)
    (hold : 1 < v (x * y)) (hlow : v tail < max (v (x ^ m)) (v (y ^ n))) :
    v x ^ m = v y ^ n ∧ 1 < v y ∧ v (x * y) ≤ v x ^ 2 := by
  have hequal : v (x ^ m) = v (y ^ n) := by
    by_contra h
    rw [← hrel, v.map_add_of_distinct_val h] at hlow
    exact lt_irrefl _ hlow
  rw [map_pow, map_pow] at hequal
  rw [map_mul] at hold ⊢
  have hy : 1 < v y := by
    by_contra! hy
    have hxm : v x ^ m ≤ 1 := hequal.trans_le (pow_le_one₀ zero_le hy)
    have hx : v x ≤ 1 := le_of_not_gt (fun h => hxm.not_gt (one_lt_pow₀ h hm.ne'))
    exact hold.not_ge ((mul_le_of_le_one_right zero_le hy).trans hx)
  have hle : v y ≤ v x := le_of_pow_le_pow_left₀ hm.ne' zero_le
    ((pow_le_pow_right₀ hy.le hmn).trans_eq hequal.symm)
  exact ⟨hequal, hy, by simpa only [pow_two] using mul_le_mul_of_nonneg_left hle (a := v x) zero_le⟩


/-- In the region E^m ≥ U^(4N), estimate every coefficient in the actual
ordinary equation by its common old-stage bound. No division by an integer
in the value group is needed. Constant and marker terms are included among
the coefficient slots. -/
theorem ordinary_cone {ι : Type*} (v : Valuation K Γ) (I : Finset ι)
    (coeff : ι → K) (slot : ι → ℕ) {x y form : K} {U : Γ} {N m n K₀ H : ℕ}
    (hU : 1 ≤ U) (hform : v form ≤ U) (hN : K₀ ≤ N) (hdeg : 4 * K₀ ≤ m)
    (hslots : ∀ i ∈ I, slot i ≤ H) (hH : 2 * H < m) (hmn : m ≤ n)
    (hcoeff : ∀ i ∈ I, v (coeff i) ≤ max (v (x * y)) U ^ K₀)
    (hrel : x ^ m + y ^ n + ∑ i ∈ I, coeff i * y ^ slot i = form ^ N)
    (hold : 1 < v (x * y)) (hgate : U ^ (4 * N) ≤ v (x * y) ^ m) :
    v x ^ m = v y ^ n ∧ 1 < v y ∧ v (x * y) ≤ v x ^ 2 := by
  let T := max (v x) (v y)
  have hxT : v x ≤ T := le_max_left ..
  have hyT : v y ≤ T := le_max_right ..
  have heT : v (x * y) ≤ T ^ 2 := by
    rw [map_mul, pow_two]
    exact mul_le_mul hxT hyT zero_le zero_le
  have hT : 1 < T := by
    by_contra! hsmall
    exact hold.not_ge (heT.trans (pow_le_one₀ zero_le hsmall))
  have hm : 0 < m := Nat.zero_le _ |>.trans_lt hH
  have hTm : 1 < T ^ m := one_lt_pow₀ hT hm.ne'
  have hUT : U ^ (2 * N) ≤ T ^ m := by
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    calc
      _ = U ^ (4 * N) := by rw [← pow_mul]; congr 1; omega
      _ ≤ v (x * y) ^ m := hgate
      _ ≤ (T ^ 2) ^ m := pow_le_pow_left₀ zero_le heT _
      _ = (T ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hpeak : T ^ m ≤ max (v (x ^ m)) (v (y ^ n)) := by
    simp only [map_pow]
    rcases max_choice (v x) (v y) with ht | ht
    · exact (congrArg (· ^ m) ht).le.trans (le_max_left _ _)
    · have hy : 1 ≤ v y := hT.le.trans_eq ht
      exact (congrArg (· ^ m) ht).le.trans ((pow_le_pow_right₀ hy hmn).trans (le_max_right _ _))
  have hcT (i : ι) (hi : i ∈ I) : v (coeff i) ^ 2 ≤ T ^ m := by
    apply (pow_le_pow_left₀ zero_le (hcoeff i hi) 2).trans
    rw [← pow_mul]
    rcases max_choice (v (x * y)) U with he | hu
    · rw [he]
      exact (pow_le_pow_left₀ zero_le heT _).trans (by
        rw [← pow_mul]
        apply pow_le_pow_right₀ hT.le
        omega)
    · rw [hu]
      exact (pow_le_pow_right₀ hU (show K₀ * 2 ≤ 2 * N by omega)).trans hUT
  have hlow : v (∑ i ∈ I, coeff i * y ^ slot i) < T ^ m := by
    apply v.map_sum_lt' (zero_lt_one.trans hTm)
    intro i hi
    rw [map_mul, map_pow]
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [mul_pow]
    have hyH : (v y ^ slot i) ^ 2 < T ^ m := by
      rw [← pow_mul]
      apply (pow_le_pow_left₀ zero_le hyT _).trans_lt
      exact pow_lt_pow_right₀ hT (by have := hslots i hi; omega)
    calc
      _ ≤ T ^ m * (v y ^ slot i) ^ 2 := mul_le_mul_of_nonneg_right (hcT i hi) zero_le
      _ < T ^ m * T ^ m := mul_lt_mul_of_pos_left hyH (zero_lt_one.trans hTm)
      _ = _ := (pow_two _).symm
  have hW : v (form ^ N) < T ^ m := by
    rw [map_pow]
    apply (pow_le_pow_left₀ zero_le hform _).trans_lt
    by_contra! hge
    have hsq := pow_le_pow_left₀ zero_le hge 2
    rw [← pow_mul U, Nat.mul_comm N 2] at hsq
    exact (pow_lt_pow_right₀ hTm (by decide : 1 < 2)).not_ge
      (by simpa only [pow_one] using hsq.trans hUT)
  apply leading_terms_force_pole v hm hmn (eq_sub_of_add_eq hrel) hold
  exact (v.map_sub_lt hW hlow).trans_le hpeak

/-- At a transverse pole W, a nonpolar ratio forces the endpoint term to
have value at least v(W)^N if every remaining term is smaller than this bound. -/
theorem transverse_forces_endpoint (v : Valuation K Γ) {x y form low : K} {m n N : ℕ}
    (hrel : x ^ m + y ^ n + low = form ^ N) (hW : 1 < v form ^ N)
    (hy : v y ≤ 1) (hlow : v low < v form ^ N) : v form ^ N ≤ v x ^ m := by
  by_contra! hsmall
  have hsum : v (x ^ m + y ^ n + low) < v form ^ N := by
    apply v.map_add_lt _ hlow
    apply v.map_add_lt
    · simpa using hsmall
    · simpa using (pow_le_one₀ (n := n) zero_le hy).trans_lt hW
  rw [hrel, map_pow] at hsum
  exact (lt_irrefl _ hsum)


/-- A nonpolar ratio at a transverse form of maximal value starts the
chronological cone. Before this happens the old endpoint and the encoded
coefficients are too small to cancel the transverse term. -/
theorem ordinary_launch {ι : Type*} (v : Valuation K Γ) (I : Finset ι)
    (coeff : ι → K) (slot : ι → ℕ) {x y form : K} {U : Γ} {N m n K₀ : ℕ}
    (hU : 1 < U) (hform : v form = U) (hK : K₀ < N) (hNm : N ≤ m)
    (hcoeff : ∀ i ∈ I, v (coeff i) ≤ max (v (x * y)) U ^ K₀)
    (hrel : x ^ m + y ^ n + ∑ i ∈ I, coeff i * y ^ slot i = form ^ N)
    (hy : v y ≤ 1) : U ^ N ≤ v x ^ m := by
  by_contra! hsmall
  have hx : v x < U := by
    by_contra! hlarge
    exact hsmall.not_ge ((pow_le_pow_right₀ hU.le hNm).trans (pow_le_pow_left₀ zero_le hlarge m))
  have he : v (x * y) ≤ U := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans hx.le
  have hlow : v (∑ i ∈ I, coeff i * y ^ slot i) < U ^ N := by
    apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hU) _)
    intro i hi
    have hc := hcoeff i hi
    rw [max_eq_right he] at hc
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hy)).trans_lt
      (hc.trans_lt (pow_lt_pow_right₀ hU hK))
  have hW := one_lt_pow₀ hU (Nat.zero_le _ |>.trans_lt hK).ne'
  exact hsmall.not_ge (by
    rw [← hform] at hW hlow ⊢
    exact transverse_forces_endpoint v hrel hW hy hlow)

/-- The ordinary presentation and its local coefficient bounds at one
valuation. Slots comprise the cubic, markers and all encoded generators. -/
structure OrdinaryValueStep (v : Valuation K Γ) (e x y form : K) (U : Γ) (N m : ℕ) where
  n : ℕ
  coefficientDegree : ℕ
  slotMax : ℕ
  slots : Finset ℕ
  coeff : ℕ → K
  endpoint : e = x * y
  equation : x ^ m + y ^ n + ∑ i ∈ slots, coeff i * y ^ i = form ^ N
  coefficient_bound : ∀ i ∈ slots, v (coeff i) ≤ max (v e) U ^ coefficientDegree
  slot_bound : ∀ i ∈ slots, i ≤ slotMax
  coefficientDegree_lt : coefficientDegree < N
  coefficientDegree_le : 4 * coefficientDegree ≤ m
  slotMax_lt : 2 * slotMax < m
  transverseDegree_le : N ≤ m
  ratioDegree_le : m ≤ n

/-- Compare two rational slopes without taking roots or passing to a divisible hull. -/
private theorem change_exponents {U E : Γ} (hU : 1 ≤ U) {a b c d : ℕ}
    (hb : b ≠ 0) (h : U ^ a ≤ E ^ b) (hslope : c * b ≤ a * d) :
    U ^ c ≤ E ^ d := by
  apply (pow_le_pow_iff_left₀ zero_le zero_le hb).mp
  calc
    (U ^ c) ^ b = U ^ (c * b) := (pow_mul ..).symm
    _ ≤ U ^ (a * d) := pow_le_pow_right₀ hU hslope
    _ = (U ^ a) ^ d := pow_mul ..
    _ ≤ (E ^ b) ^ d := pow_le_pow_left₀ zero_le h d
    _ = (E ^ d) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b d]

/-- Once a regular index has a nonpositive ratio size, every later ratio
through the specified finite stage has a pole. Slopes use integer powers in
the original ordered value group. Only the inequalities for the indicated
prefix are used. -/
theorem later_ratio_gt_one (K : ℕ) (U : Γ) (E d : ℕ → Γ) (N m : ℕ → ℕ)
    (regular : ℕ → Prop) (hU : 1 < U) (hN : ∀ t < K, 0 < N t)
    (hm : ∀ t < K, 0 < m t)
    (hslope : ∀ t, t + 1 < K → m t * N (t + 1) * 4 ≤ N t * m (t + 1))
    (hcone : ∀ t < K, 1 < E t → U ^ (4 * N t) ≤ (E t) ^ (m t) →
      1 < d t ∧ E t ≤ (E (t + 1)) ^ 2)
    (hlaunch : ∀ t < K, regular t → d t ≤ 1 → U ^ (N t) ≤ (E (t + 1)) ^ (m t))
    {i j : ℕ} (hij : i < j) (hj : j < K) (hi : regular i) (hbad : d i ≤ 1) :
    1 < d j := by
  have hiK := hij.trans hj
  let inCone (t : ℕ) := U ^ (4 * N t) ≤ (E t) ^ (m t)
  have endpoint_gt (t : ℕ) (ht : t < K) (h : inCone t) : 1 < E t := by
    by_contra! he
    have hpow : (E t) ^ (m t) ≤ 1 := pow_le_one₀ zero_le he
    have hpos := one_lt_pow₀ hU (Nat.mul_pos (by decide : 0 < 4) (hN t ht)).ne'
    exact hpos.not_ge (h.trans hpow)
  have all_cones (t : ℕ) (hit : i + 1 ≤ t) (ht : t < K) : inCone t := by
    induction t, hit using Nat.le_induction with
    | base =>
      exact change_exponents hU.le (hm i hiK).ne' (hlaunch i hiK hi hbad)
        (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hslope i ht)
    | succ t hit ih =>
      have htK := (Nat.lt_succ_self t).trans ht
      have h := ih htK
      have hE := (hcone t htK (endpoint_gt t htK h) h).2
      have hbound : U ^ (4 * N t) ≤ (E (t + 1)) ^ (2 * m t) := by
        exact (h.trans (pow_le_pow_left₀ zero_le hE _)).trans_eq (pow_mul ..).symm
      apply change_exponents hU.le (Nat.mul_pos (by decide : 0 < 2) (hm t htK)).ne' hbound
      nlinarith only [hslope t ht, Nat.zero_le (N t * m (t + 1))]
  have h := all_cones j hij hj
  exact (hcone j hj (endpoint_gt j hj h) h).1

/-- At most one nonpolar ratio can have a large transverse form once the
chronological cone makes all the ratios following such an index polar. -/
theorem nonpolar_card_le {s : ℕ} (T : Finset ℕ) (size form : ℕ → Γ) (U : Γ)
    (hexception : (T.filter (fun i => form i < U)).card < s)
    (hlater : ∀ i ∈ T, ∀ j ∈ T, i < j → U ≤ form i → size i ≤ 1 → 1 < size j) :
    (T.filter (fun i => size i ≤ 1)).card ≤ s := by
  classical
  let bad := T.filter (fun i => size i ≤ 1)
  let exc := T.filter (fun i => form i < U)
  by_cases h : ∃ i ∈ T, U ≤ form i ∧ size i ≤ 1
  · obtain ⟨i, hi, hlarge, hbad⟩ := h
    have hsub : bad ⊆ insert i exc := by
      intro j hj
      obtain ⟨hjT, hsmall⟩ := Finset.mem_filter.mp hj
      by_cases hexc : form j < U
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjT, hexc⟩)
      · apply Finset.mem_insert.mpr
        left
        exact le_antisymm (le_of_not_gt (fun hij =>
          hsmall.not_gt (hlater i hi j hjT hij hlarge hbad)))
          (le_of_not_gt (fun hji => hbad.not_gt (hlater j hjT i hi hji (le_of_not_gt hexc) hsmall)))
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans hexception)
  · have hsub : bad ⊆ exc := by
      intro i hi
      obtain ⟨hiT, hsmall⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiT, lt_of_not_ge (fun hiU => h ⟨i, hiT, hiU, hsmall⟩)⟩
    exact (Finset.card_le_card hsub).trans hexception.le

/-- Pairwise disjoint supports cannot all meet a set of fewer indices than
there are supports. -/
private theorem exists_block_avoiding {r : ℕ} (B : Fin r → Finset ℕ)
    (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (bad : Finset ℕ) (hbad : bad.card < r) :
    ∃ b, ∀ i ∈ B b, i ∉ bad := by
  classical
  by_contra! h
  choose pick hin hbadmem using h
  let g (b : Fin r) : bad := ⟨pick b, hbadmem b⟩
  have hg : Function.Injective g := by
    intro a b he
    by_contra hne
    have heq : pick a = pick b := congrArg Subtype.val he
    exact (Finset.disjoint_left.mp (hdisj a b hne)) (hin a) (heq ▸ hin b)
  exact hbad.not_ge (by simpa using Fintype.card_le_of_injective g hg)

/-- A block avoiding the nonpolar indices has a pole for every choice of
positive integer exponents on its nonempty support. -/
theorem exists_weighted_block_pole {r : ℕ} (v : Valuation K Γ) (y : ℕ → K)
    (T : Finset ℕ) (hbad : (T.filter (fun i => v (y i) ≤ 1)).card < r)
    (B : Fin r → Finset ℕ) (hT : ∀ b, B b ⊆ T) (hne : ∀ b, (B b).Nonempty)
    (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (weight : Fin r → ℕ → ℕ) (hw : ∀ b, ∀ i ∈ B b, 0 < weight b i) :
    ∃ b, 1 < v (∏ i ∈ B b, y i ^ weight b i) := by
  classical
  obtain ⟨b, hb⟩ := exists_block_avoiding B hdisj _ hbad
  refine ⟨b, ?_⟩
  rw [map_prod]
  simp only [map_pow]
  have hlarge (i : ℕ) (hi : i ∈ B b) : 1 < v (y i) :=
    lt_of_not_ge (fun h => hb i hi (Finset.mem_filter.mpr ⟨hT b hi, h⟩))
  simpa using Finset.prod_lt_prod_of_nonempty₀ (f := fun _ : ℕ => (1 : Γ))
    (fun _ _ => zero_lt_one) (fun i hi => one_lt_pow₀ (hlarge i hi) (hw b i hi).ne') (hne b)


/-- Combine the finite-stage valuation estimates at all ordinary indices.
There are s+1 disjoint blocks on an (s+1)-dimensional stage. If the transverse
coordinates have no poles, finiteness over each endpoint projection instead
forces a pole on every old endpoint. -/
theorem mixed_blocks_detect_pole {s length : ℕ} (f : k →+* K) (v : Valuation K Γ)
    (hconst : ∀ c : k, v (f c) ≤ 1) (u : Fin s → K) (θ : ℕ → k)
    (hθ : Set.InjOn θ (Finset.range length)) (e y : ℕ → K) (N m : ℕ → ℕ)
    (U : Γ) (hU : 1 ≤ U) (hupper : ∀ j, v (u j) ≤ U)
    (hattained : 1 < U → ∃ j, U ≤ v (u j))
    (hvertical : U = 1 → ∀ i < length, 1 < v (e i))
    (step : ∀ i < length, OrdinaryValueStep v (e i) (e (i + 1)) (y i)
      (transverseForm f (θ i) u) U (N i) (m i))
    (hslope : ∀ i, i + 1 < length → m i * N (i + 1) * 4 ≤ N i * m (i + 1))
    (B : Fin (s + 1) → Finset ℕ) (hB : ∀ b, B b ⊆ Finset.range length)
    (hne : ∀ b, (B b).Nonempty) (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (weight : Fin (s + 1) → ℕ → ℕ) (hw : ∀ b, ∀ i ∈ B b, 0 < weight b i)
    (scalar : Fin (s + 1) → k) (hscalar : ∀ b, scalar b ≠ 0) :
    ∃ b, 1 < v (f (scalar b) * ∏ i ∈ B b, y i ^ weight b i) := by
  classical
  let L (i : ℕ) := transverseForm f (θ i) u
  have hL (i : ℕ) : v (L i) ≤ U := transverseForm_le f v hconst _ u U hupper
  have hcone (i : ℕ) (hi : i < length) (he : 1 < v (e i))
      (hg : U ^ (4 * N i) ≤ v (e i) ^ m i) :
      1 < v (y i) ∧ v (e i) ≤ v (e (i + 1)) ^ 2 := by
    let t := step i hi
    rw [t.endpoint] at he hg ⊢
    exact (ordinary_cone v t.slots t.coeff id hU (hL i) t.coefficientDegree_lt.le
      t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le
      (t.endpoint ▸ t.coefficient_bound) t.equation he hg).2
  have hcount : ((Finset.range length).filter (fun i => v (y i) ≤ 1)).card < s + 1 := by
    rcases hU.eq_or_lt with h | hpos
    · have hnone : (Finset.range length).filter (fun i => v (y i) ≤ 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hi
        have he := hvertical h.symm i (Finset.mem_range.mp hi)
        exact hbad.not_gt (hcone i (Finset.mem_range.mp hi) he (by
          simpa only [← h, one_pow] using one_le_pow₀ he.le)).1
      simp [hnone]
    · have hexc := exceptional_transverse_card_lt f v hconst θ u
          (zero_lt_one.trans hpos) (hattained hpos) (Finset.range length) hθ
      apply Nat.lt_succ_of_le (nonpolar_card_le (Finset.range length)
        (fun i => v (y i)) (fun i => v (L i)) U hexc ?_)
      intro i _ j hj hij hi hbad
      apply later_ratio_gt_one length U (fun t => v (e t)) (fun t => v (y t)) N m
        (fun t => U ≤ v (L t)) hpos
        (fun t ht => Nat.zero_le _ |>.trans_lt (step t ht).coefficientDegree_lt)
        (fun t ht => Nat.zero_le _ |>.trans_lt (step t ht).slotMax_lt)
        hslope hcone _ hij (Finset.mem_range.mp hj) hi hbad
      intro a ha hregular hratio
      let t := step a ha
      exact ordinary_launch v t.slots t.coeff id hpos (le_antisymm (hL a) hregular)
        t.coefficientDegree_lt t.transverseDegree_le (t.endpoint ▸ t.coefficient_bound)
        t.equation hratio
  obtain ⟨b, hb⟩ := exists_weighted_block_pole v y (Finset.range length) hcount B hB hne hdisj weight hw
  exact ⟨b, by rwa [map_mul, value_of_nonzero_constant f v hconst (hscalar b), one_mul]⟩


/-- The transverse maximum includes one, so it is also defined for the empty
tuple of a curve. -/
def transverseMaximum {s : ℕ} (v : Valuation K Γ) (u : Fin s → K) : Γ :=
  max 1 (Finset.univ.sup (fun j => v (u j)))

theorem le_transverseMaximum {s : ℕ} (v : Valuation K Γ) (u : Fin s → K) (j : Fin s) :
    v (u j) ≤ transverseMaximum v u :=
  (Finset.le_sup (f := fun j : Fin s => v (u j)) (Finset.mem_univ j)).trans (le_max_right _ _)

theorem transverseMaximum_attained {s : ℕ} (v : Valuation K Γ) (u : Fin s → K)
    (h : 1 < transverseMaximum v u) : ∃ j, transverseMaximum v u ≤ v (u j) := by
  by_contra! hsmall
  have hsup : Finset.univ.sup (fun j => v (u j)) < transverseMaximum v u :=
    (Finset.sup_lt_iff (bot_le.trans_lt h)).mpr (fun j _ => hsmall j)
  exact (lt_irrefl (transverseMaximum v u)) (max_lt h hsup)

section FiniteType

variable [Algebra k K]

/-- A pole on a finite-type affine stage is detected by a block. Testing all
valuation subrings proves finiteness over the algebra generated by the blocks. -/
theorem finite_over_blocks_of_valuation_detection {ι : Type*} (B : Subalgebra k K)
    [Algebra.FiniteType k B] (block : ι → B)
    (hdetect : ∀ W : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ W) →
      (∃ x : B, (x : K) ∉ W) → ∃ i, (block i : K) ∉ W) :
    Module.Finite (Algebra.adjoin k (Set.range block)) B := by
  let C := Algebra.adjoin k (Set.range block)
  let : Algebra C K := (B.val.toRingHom.comp C.val.toRingHom).toAlgebra
  let incl : B →ₐ[C] K := { B.val.toRingHom with commutes' := fun _ => rfl }
  have hintegral : Algebra.IsIntegral C B := by
    constructor
    intro x
    apply (isIntegral_algHom_iff incl Subtype.val_injective).mp
    change (x : K) ∈ integralClosure C K
    by_contra hnot
    obtain ⟨W, hW, hx⟩ :=
      (integralClosure C K).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
    have hC (c : C) : algebraMap C K c ∈ W := hW ((integralClosure C K).algebraMap_mem c)
    obtain ⟨i, hi⟩ := hdetect W (fun c => hC (algebraMap k C c)) ⟨x, hx⟩
    exact hi (hC ⟨block i, Algebra.subset_adjoin (Set.mem_range_self i)⟩)
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hintegral, Algebra.FiniteType.of_restrictScalars_finiteType k C B⟩

/-- When the number of blocks is the stage transcendence degree, their finite
projection exhibits them as a transcendence basis. -/
theorem block_transcendenceBasis_of_finite {r : ℕ} (B : Subalgebra k K)
    (block : Fin r → B) (hfin : Module.Finite (Algebra.adjoin k (Set.range block)) B)
    (hdim : (r : Cardinal) ≤ Algebra.trdeg k B) : IsTranscendenceBasis k block := by
  let := hfin
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
  simpa using hdim


/-- An affine stage integral over an endpoint and the transverse coordinates
is contained in every valuation ring containing these data and the constants. -/
theorem stage_mem_of_integral_coordinates (A : Subalgebra k K) (coordinates : Set A)
    (hstage : Algebra.IsIntegral (Algebra.adjoin k coordinates) A)
    (W : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ W)
    (hcoord : ∀ x ∈ coordinates, (x : K) ∈ W) (x : A) : (x : K) ∈ W := by
  let C := Algebra.adjoin k coordinates
  let : Algebra C K := (A.val.toRingHom.comp C.val.toRingHom).toAlgebra
  let incl : A →ₐ[C] K := { A.val.toRingHom with commutes' := fun _ => rfl }
  let V : Subalgebra k K := { W.toSubring with algebraMap_mem' := hk }
  have hCV : C ≤ V.comap A.val := (Algebra.adjoin_le_iff.mpr hcoord)
  let lift : C →+* W := (algebraMap C K).codRestrict W.toSubring (fun c => hCV c.property)
  have hx : W.subtype.IsIntegralElem (x : K) := by
    apply RingHom.IsIntegralElem.of_comp (f := lift)
    exact (isIntegral_algHom_iff incl Subtype.val_injective).mpr (hstage.isIntegral x)
  obtain ⟨z, hz⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := W)).mp hx
  exact hz ▸ z.property

/-- The block polynomial in the affine stage, including its nonzero scalar. -/
def weightedBlock {s : ℕ} (A : Subalgebra k K) (y : ℕ → A) (B : Fin s → Finset ℕ)
    (weight : Fin s → ℕ → ℕ) (scalar : Fin s → k) (b : Fin s) : A :=
  algebraMap k A (scalar b) * ∏ i ∈ B b, y i ^ weight b i

/-- Finite projection on an actual common stage, conditional on the ordinary
equations with their coefficient bounds and integrality over the individual
endpoint projections. The test ranges over arbitrary-rank valuation subrings. -/
theorem finite_mixed_projection {s length : ℕ} (A : Subalgebra k K)
    [Algebra.FiniteType k A] (u : Fin s → A) (θ : ℕ → k)
    (hθ : Set.InjOn θ (Finset.range length)) (e y : ℕ → A) (N m : ℕ → ℕ)
    (hstage : ∀ i < length, Algebra.IsIntegral
      (Algebra.adjoin k (insert (e i) (Set.range u))) A)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) →
      (∃ x : A, (x : K) ∉ W) → ∀ i < length, OrdinaryValueStep W.valuation
        (e i : K) (e (i + 1) : K) (y i : K)
        (transverseForm (algebraMap k K) (θ i) (fun j => (u j : K)))
        (transverseMaximum W.valuation (fun j => (u j : K))) (N i) (m i))
    (hslope : ∀ i, i + 1 < length → m i * N (i + 1) * 4 ≤ N i * m (i + 1))
    (B : Fin (s + 1) → Finset ℕ) (hB : ∀ b, B b ⊆ Finset.range length)
    (hne : ∀ b, (B b).Nonempty) (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (weight : Fin (s + 1) → ℕ → ℕ) (hw : ∀ b, ∀ i ∈ B b, 0 < weight b i)
    (scalar : Fin (s + 1) → k) (hscalar : ∀ b, scalar b ≠ 0) :
    Module.Finite (Algebra.adjoin k (Set.range (weightedBlock A y B weight scalar))) A := by
  classical
  apply finite_over_blocks_of_valuation_detection
  intro W hk hmiss
  let U := transverseMaximum W.valuation (fun j => (u j : K))
  have hu (j : Fin s) : W.valuation (u j : K) ≤ U :=
    le_transverseMaximum W.valuation (fun j : Fin s => (u j : K)) j
  have he (h : U = 1) (i : ℕ) (hi : i < length) : 1 < W.valuation (e i : K) := by
    by_contra! hbad
    obtain ⟨x, hx⟩ := hmiss
    apply hx
    apply stage_mem_of_integral_coordinates A _ (hstage i hi) W hk _ x
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨j, rfl⟩
    · exact (W.valuation_le_one_iff _).mp hbad
    · exact (W.valuation_le_one_iff _).mp ((hu j).trans_eq h)
  obtain ⟨b, hb⟩ := mixed_blocks_detect_pole (algebraMap k K) W.valuation
    (fun c => (W.valuation_le_one_iff _).mpr (hk c)) (fun j => (u j : K)) θ hθ
    (fun i => (e i : K)) (fun i => (y i : K)) N m U (le_max_left _ _) hu
    (transverseMaximum_attained _ _) he (step W hk hmiss) hslope B hB hne hdisj weight hw scalar hscalar
  refine ⟨b, fun h => hb.not_ge ?_⟩
  have hb' := (W.valuation_le_one_iff _).mpr h
  simpa [weightedBlock, SubmonoidClass.coe_finsetProd] using hb'

end FiniteType

end HereditaryAtomicity.PrimeCounterexample.MixedProjection
