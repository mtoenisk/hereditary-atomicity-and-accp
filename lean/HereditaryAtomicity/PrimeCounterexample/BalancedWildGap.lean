import HereditaryAtomicity.CharTwoCounterexample.FactorCoverBound
import HereditaryAtomicity.PrimeCounterexample.BalancedWildGroup
import HereditaryAtomicity.PrimeCounterexample.BalancedWildInitial
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Cancellation in a block of the balanced split

Translation from the corrected coordinate to the original one costs at most
the degree of the block times the improvement in the order of the coordinate.
This is the change of basis for the balanced-cover calculation.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open Polynomial

private theorem natCast_order_nonneg {E : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) (n : ℕ) : 0 ≤ w (n : E) := by
  induction n with
  | zero => simp
  | succ n ih => exact_mod_cast (show 0 ≤ w ((n : E) + 1) from
      w.map_le_add ih (by simp))

private theorem taylor_coeff_eq_sum {K : Type*} [Field K] (Q : K[X]) (c : K) (j : ℕ) :
    (Q.taylor c).coeff j = ∑ i ∈ Q.support, ((i.choose j : K) * Q.coeff i) * c ^ (i-j) := by
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Corrected monomials whose orders are distinct modulo the old integers
give an upper bound on the order of the block by each individual term.
Degree less than the reduced denominator is enough. -/
theorem corrected_order_le_of_denominator {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ k : K, k ≠ 0 → ∃ m : ℤ, w (algebraMap K E k) = ↑(m : ℚ))
    {p : ℕ} {b : ℤ} (hp : IsCoprime (p : ℤ) b) (y : E)
    (hy : w y = ↑((b : ℚ) / p)) (Q : K[X]) (hQ : Q.natDegree < p) (j : Fin p) :
    w (aeval y Q) ≤ w (algebraMap K E (Q.coeff j) * y ^ (j : ℕ)) := by
  let term (i : Fin p) := algebraMap K E (Q.coeff i) * y ^ (i : ℕ)
  have h := CharTwoCounterexample.signed_sum_order_le w (N := p) (d := 1)
    one_ne_zero (a := b) (by simpa using hp) 0 term Finset.univ (i := j)
  have hform (i : Fin p) (_ : i ∈ Finset.univ) (hi : term i ≠ 0) :
      ∃ m : ℤ, w (term i) = ↑(0 + ((i.val : ℚ) * b / p + (m : ℚ) / (1 : ℕ))) := by
    have hci : Q.coeff i ≠ 0 := by
      intro h
      simp [term, h] at hi
    obtain ⟨m, hm⟩ := hold _ hci
    refine ⟨m, ?_⟩
    simp only [term, w.map_mul, w.map_pow, hm, hy, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul, Nat.cast_one, div_one, zero_add]
    ring
  convert h hform (Finset.mem_univ j) using 1
  simp only [term, Polynomial.aeval_eq_sum_range' hQ, Algebra.smul_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap K E (Q.coeff i) * y ^ i)]

/-- Compare the coefficient of each original power with the value of the
translated block. The order of the translating constant may be larger than
the raw order; this includes the unshifted case. -/
theorem translated_block_order_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) (x : E) (a : K) (Q : K[X]) {N : ℕ}
    (hdeg : Q.natDegree ≤ N) {d loss : ℚ} (hloss : 0 ≤ loss)
    (hx : w x = ↑d) (ha : (d : WithTop ℚ) ≤ w (algebraMap K E a))
    (hy : w (x - algebraMap K E a) = ↑(d + loss))
    (hcorrected : ∀ i ∈ Q.support,
      w (aeval (x - algebraMap K E a) Q) ≤
        w (algebraMap K E (Q.coeff i) * (x - algebraMap K E a) ^ i)) (j : ℕ) :
    w (aeval (x - algebraMap K E a) Q) ≤
      w (algebraMap K E ((Q.taylor (-a)).coeff j) * x ^ j) + ↑((N : ℚ) * loss) := by
  classical
  by_cases hz : Q = 0
  · simp [hz]
  let term (i : ℕ) := (((i.choose j : E) * algebraMap K E (Q.coeff i)) *
      (-(algebraMap K E a)) ^ (i-j)) * x ^ j
  have hraw : algebraMap K E ((Q.taylor (-a)).coeff j) * x ^ j =
      ∑ i ∈ Q.support, term i := by
    rw [taylor_coeff_eq_sum, map_sum, Finset.sum_mul]
    simp only [map_mul, map_natCast, map_pow, map_neg, term]
  have hone (i : ℕ) (hi : i ∈ Q.support) :
      w (aeval (x - algebraMap K E a) Q) ≤ w (term i) + ↑((N : ℚ) * loss) := by
    by_cases hij : i < j
    · simp [term, Nat.choose_eq_zero_of_lt hij]
    have hji := Nat.le_of_not_gt hij
    have hsum : (i-j : ℕ) + j = i := Nat.sub_add_cancel hji
    have hcoeff := hcorrected i hi
    have hnum := natCast_order_nonneg w (i.choose j)
    have hbase : (i - j) • (d : WithTop ℚ) ≤ (i-j) • w (-(algebraMap K E a)) := by
      rw [w.map_neg]
      exact nsmul_le_nsmul_right ha _
    have hiN : i ≤ N := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hdeg
    have harith : i • (↑(d + loss) : WithTop ℚ) ≤
        (i-j) • (d : WithTop ℚ) + j • (d : WithTop ℚ) + ↑((N : ℚ)*loss) := by
      rw [← add_nsmul, hsum]
      simp only [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul]
      have hiN' : (i : ℚ) ≤ N := by exact_mod_cast hiN
      nlinarith [mul_nonneg (sub_nonneg.mpr hiN') hloss]
    rw [w.map_mul, w.map_pow, hy] at hcoeff
    apply hcoeff.trans
    simp only [term, w.map_mul, w.map_pow, hx]
    calc
      _ ≤ w (algebraMap K E (Q.coeff i)) +
          ((i-j) • (d : WithTop ℚ) + j • (d : WithTop ℚ) + ↑((N : ℚ)*loss)) :=
        add_le_add_right harith _
      _ ≤ w ((i.choose j : E)) + w (algebraMap K E (Q.coeff i)) +
          (i - j) • w (-(algebraMap K E a)) + j • (d : WithTop ℚ) +
          ↑((N : ℚ)*loss) := by
        calc
          _ = 0 + w (algebraMap K E (Q.coeff i)) + (i-j) • (d : WithTop ℚ) +
              j • (d : WithTop ℚ) + ↑((N : ℚ)*loss) := by simp [add_assoc]
          _ ≤ _ := by gcongr
  obtain ⟨i, hi, hmin⟩ := Q.support.exists_min_image (fun i => w (term i))
    ((Polynomial.support_nonempty).mpr hz)
  rw [hraw]
  exact (hone i hi).trans (add_le_add_left (w.map_le_sum hmin) _)

private theorem eval_as_fin_sum {K E : Type*} [Field K] [Field E] [Algebra K E]
    (y : E) (P : K[X]) {p : ℕ} (hP : P.natDegree < p) :
    aeval y P = ∑ i : Fin p, algebraMap K E (P.coeff i) * y ^ (i : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap K E (P.coeff i) * y ^ i),
    Polynomial.aeval_eq_sum_range' hP]
  simp only [Algebra.smul_def]

/-- For a block occupying at most `p` consecutive powers of the raw
coordinate, the uniform loss is at most `(p-1)*loss`. The hypothesis on
the corrected powers applies to either source of noncancellation. -/
theorem raw_block_order_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {p : ℕ} (hp : 0 < p)
    (x : E) (a : K) {d loss : ℚ} (hloss : 0 ≤ loss)
    (hx : w x = ↑d) (ha : (d : WithTop ℚ) ≤ w (algebraMap K E a))
    (hy : w (x - algebraMap K E a) = ↑(d + loss))
    (hcorrected : ∀ (c : Fin p → K) (j : Fin p),
      w (∑ i : Fin p, algebraMap K E (c i) * (x - algebraMap K E a) ^ (i : ℕ)) ≤
      w (algebraMap K E (c j) * (x - algebraMap K E a) ^ (j : ℕ)))
    (g : Fin p → K) (j : Fin p) :
    w (∑ i : Fin p, algebraMap K E (g i) * x ^ (i : ℕ)) ≤
      w (algebraMap K E (g j) * x ^ (j : ℕ)) + ↑(((p-1 : ℕ) : ℚ) * loss) := by
  classical
  let P := Polynomial.ofFn p g
  let Q := P.taylor a
  have hP : P.natDegree < p := Polynomial.ofFn_natDegree_lt hp g
  have hQ : Q.natDegree < p := by simpa only [Q, Polynomial.natDegree_taylor] using hP
  have hterm (i : Fin p) : P.coeff i = g i :=
    Polynomial.ofFn_coeff_eq_val_of_lt g i.isLt
  have heval : aeval (x - algebraMap K E a) Q = aeval x P := by
    simp only [Q, Polynomial.aeval_def, Polynomial.taylor_apply, Polynomial.eval₂_comp,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_add_cancel]
  have hinv : Q.taylor (-a) = P := by simp [Q, Polynomial.taylor_taylor]
  have h := translated_block_order_le w x a Q (N := p-1) (by omega) hloss hx ha hy
    (fun i hi => by
      have hi' := (Polynomial.le_natDegree_of_mem_supp _ hi).trans_lt hQ
      rw [eval_as_fin_sum _ _ hQ]
      exact hcorrected (fun j => Q.coeff j) ⟨i, hi'⟩) j
  simpa only [heval, hinv, eval_as_fin_sum _ _ hP, hterm] using h

/-- Fractional order of reduced denominator `p` makes the first `p` powers
of the corrected coordinate distinguishable. -/
theorem corrected_order_le_term_of_denominator {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ k : K, k ≠ 0 → ∃ m : ℤ, w (algebraMap K E k) = ↑(m : ℚ))
    {p : ℕ} {b : ℤ} (hp : IsCoprime (p : ℤ) b) (y : E)
    (hy : w y = ↑((b : ℚ) / p)) (g : Fin p → K) (j : Fin p) :
    w (∑ i : Fin p, algebraMap K E (g i) * y ^ (i : ℕ)) ≤
      w (algebraMap K E (g j) * y ^ (j : ℕ)) := by
  classical
  have hQ := Polynomial.ofFn_natDegree_lt (Nat.zero_lt_of_lt j.isLt) g
  have h := corrected_order_le_of_denominator w hold hp y hy (Polynomial.ofFn p g) hQ j
  rw [eval_as_fin_sum _ _ hQ] at h
  simpa only [Polynomial.ofFn_coeff_eq_val_of_lt g (Fin.isLt _), Fin.eta] using h

/-- If corrected powers do not cancel, the order of a nonzero original
block lies in the group generated by the old integers and the corrected
coordinate's order. This allows separation of the outer blocks. -/
theorem raw_block_order_grid {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ k : K, k ≠ 0 → ∃ m : ℤ, w (algebraMap K E k) = ↑(m : ℚ))
    {p D : ℕ} (hp : 0 < p) (hD : D ≠ 0) (x : E) (a : K) {b : ℤ}
    (hy : w (x - algebraMap K E a) = ↑((b : ℚ) / D))
    (hcorrected : ∀ (c : Fin p → K) (j : Fin p),
      w (∑ i : Fin p, algebraMap K E (c i) * (x - algebraMap K E a) ^ (i : ℕ)) ≤
        w (algebraMap K E (c j) * (x - algebraMap K E a) ^ (j : ℕ)))
    (g : Fin p → K) (hne : (∑ i : Fin p, algebraMap K E (g i) * x ^ (i : ℕ)) ≠ 0) :
    ∃ m : ℤ, w (∑ i : Fin p, algebraMap K E (g i) * x ^ (i : ℕ)) = ↑((m : ℚ) / D) := by
  classical
  let P := Polynomial.ofFn p g
  let y := x - algebraMap K E a
  let Q := P.taylor a
  let t (i : Fin p) := algebraMap K E (Q.coeff i) * y ^ (i : ℕ)
  have hP : P.natDegree < p := Polynomial.ofFn_natDegree_lt hp g
  have hQ : Q.natDegree < p := by simpa only [Q, Polynomial.natDegree_taylor] using hP
  have hterm (i : Fin p) : P.coeff i = g i :=
    Polynomial.ofFn_coeff_eq_val_of_lt g i.isLt
  have hsum : (∑ i : Fin p, t i) = ∑ i : Fin p, algebraMap K E (g i) * x ^ (i : ℕ) := by
    change (∑ i : Fin p, algebraMap K E (Q.coeff i) * y ^ (i : ℕ)) = _
    rw [← eval_as_fin_sum _ _ hQ]
    have heval : aeval y Q = aeval x P := by
      simp only [Q, y, Polynomial.aeval_def, Polynomial.taylor_apply, Polynomial.eval₂_comp,
        Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_add_cancel]
    simp only [heval, eval_as_fin_sum _ _ hP, hterm]
  let i₀ : Fin p := ⟨0, hp⟩
  obtain ⟨i, hi, hmin⟩ := Finset.univ.exists_min_image (fun i => w (t i))
    ⟨i₀, Finset.mem_univ _⟩
  have heq : w (∑ j : Fin p, t j) = w (t i) :=
    le_antisymm (hcorrected (fun j => Q.coeff j) i) (w.map_le_sum hmin)
  have hcoef : Q.coeff i ≠ 0 := by
    intro hz
    have htop : w (t i) = ⊤ := by simp [t, hz]
    exact w.ne_top_iff.mpr hne ((congrArg w hsum).symm.trans (heq.trans htop))
  obtain ⟨k, hk⟩ := hold _ hcoef
  refine ⟨k*D + i.val*b, ?_⟩
  rw [← hsum, heq]
  simp only [t, y, w.map_mul, w.map_pow, hk, hy, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul]
  push_cast
  field_simp

open HereditaryAtomicity.CharTwoCounterexample IsLocalRing

/-- Local information shared by all coefficient arrays in a wild balanced
cover. The loss is for a whole row of p consecutive powers. -/
structure WildExpansionBounds (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) (p L : ℕ) (b c : E) (A : ℤ) (ν loss : ℚ) : Prop where
  coprime : IsCoprime (L : ℤ) ((p : ℤ)*A)
  first : w b = ↑((A : ℚ)/L)
  step_eq : (A : ℚ)/L = -ν
  second_le : w c ≤ ↑(-ν)
  step_nonneg : 0 ≤ ν
  room : loss ≤ ((L : ℚ)/2-1)*ν
  grid : ∀ u : Fin p → K, (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≠ 0 →
    ∃ z : ℤ, w (∑ j, algebraMap K E (u j)*(b^L)^j.val) = ↑((z : ℚ)/p)
  term_le : ∀ (u : Fin p → K) (i : Fin p),
    w (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≤
      w (algebraMap K E (u i)*(b^L)^i.val) + ↑loss

theorem WildExpansionBounds.first_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    {w : AddValuation E (WithTop ℚ)} {p L : ℕ} {b c : E} {A : ℤ} {ν loss : ℚ}
    (H : WildExpansionBounds K w p L b c A ν loss) : w b ≤ ↑(-ν) := by
  rw [H.first, H.step_eq]

private theorem corrected_row_bounds {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hold : ∀ k : K, k ≠ 0 → ∃ t : ℤ, w (algebraMap K E k) = ↑(t : ℚ))
    (x : E) (a : K) (δ : E) {A s : ℤ} {loss : ℚ} (hx : w x = ↑(A : ℚ))
    (hxy : x - algebraMap K E a = δ) (horder : w δ = ↑((s : ℚ)/d))
    (hgain : (s : ℚ)/d = A+loss) (hloss : 0 ≤ loss)
    (hsep : (d = p ∧ IsCoprime (p : ℤ) s) ∨
      ∃ (z : K) (u : (AddValuation.toValuation w).valuationSubring)
        (c : oldResidues K (AddValuation.toValuation w)),
        δ = algebraMap K E z * (u : E) ∧
        (∀ b : oldResidues K _, b ^ p ≠ c) ∧ residue _ u ^ p = (c : ResidueField _)) :
    (∀ u : Fin p → K, (∑ j, algebraMap K E (u j)*x^j.val) ≠ 0 →
      ∃ z : ℤ, w (∑ j, algebraMap K E (u j)*x^j.val) = ↑((z : ℚ)/d)) ∧
    (∀ (u : Fin p → K) (i : Fin p), w (∑ j, algebraMap K E (u j)*x^j.val) ≤
      w (algebraMap K E (u i)*x^i.val) + ↑(((p-1 : ℕ) : ℚ)*loss)) := by
  have hraw : w (x - algebraMap K E a) = ↑((s : ℚ)/d) :=
    (congrArg w hxy).trans horder
  have ha : ((A : ℚ) : WithTop ℚ) ≤ w (algebraMap K E a) := by
    rw [show algebraMap K E a = x - (x - algebraMap K E a) by ring]
    apply w.map_le_sub hx.ge
    rw [hraw, hgain, WithTop.coe_le_coe]
    linarith
  have hterms (g : Fin p → K) (j : Fin p) :
      w (∑ i : Fin p, algebraMap K E (g i) * (x - algebraMap K E a) ^ (i : ℕ)) ≤
        w (algebraMap K E (g j) * (x - algebraMap K E a) ^ (j : ℕ)) := by
    rw [hxy]
    rcases hsep with ⟨rfl, hs⟩ | ⟨z, u, c, heq, hnopow, hres⟩
    · exact corrected_order_le_term_of_denominator w hold hs δ horder g j
    · rw [heq]
      exact corrected_order_le_term_of_nonpower_residue w hp u c hnopow hres z g j
  exact ⟨raw_block_order_grid w hold hp.pos hd x a hraw hterms,
    raw_block_order_le w hp.pos x a hloss hx ha
      (hraw.trans (congrArg (fun q : ℚ => (q : WithTop ℚ)) hgain)) hterms⟩

/-- The wild affine bound for the actual presented cover, in both cases of
the balanced-cover argument. A corrected coordinate of fractional order separates the powers by
their values. In the other case a normalized residue supplies the independence.
The least new pole size is attained by the first coordinate. -/
theorem greatest_new_order_of_corrected_coordinate {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ)) (f : R) (m n : ℕ) {p L d : ℕ}
    (hp : p.Prime) (hdeg : p*L = m+n+2) (hL : 1 < L) (hd : d ≠ 0) {A s : ℤ}
    (hcop : IsCoprime (L : ℤ) ((d : ℤ)*A))
    (φ : FactorCover.Ring f (m+1) (n+1) →ₐ[R] E)
    (haff : ∀ r : R, algebraMap R E r ≠ 0 → w (algebraMap R E r) ≤ 0)
    (hold : ∀ k : K, k ≠ 0 → ∃ t : ℤ, w (algebraMap K E k) = ↑(t : ℚ))
    {μ loss : ℚ} (hμ : 0 ≤ μ) (hstep : (A : ℚ)/L = -μ)
    (hloss : 0 ≤ loss) (hroom : ((p-1 : ℕ) : ℚ)*loss ≤ ((L : ℚ)/2 - 1)*μ)
    (hb : w (φ (FactorCover.B f (m+1) (n+1))) = ↑((A : ℚ)/L))
    (hc : w (φ (FactorCover.C f (m+1) (n+1))) ≤ ↑(-μ))
    (a : K) (δ : E)
    (hδ : φ (FactorCover.B f (m+1) (n+1)) ^ L - algebraMap K E a = δ)
    (horder : w δ = ↑((s : ℚ) / d)) (hgain : (s : ℚ)/d = A+loss)
    (hsep : (d = p ∧ IsCoprime (p : ℤ) s) ∨
      ∃ (z : K) (u : (AddValuation.toValuation w).valuationSubring)
        (c : oldResidues K (AddValuation.toValuation w)),
        δ = algebraMap K E z * (u : E) ∧
        (∀ b : oldResidues K _, b ^ p ≠ c) ∧ residue _ u ^ p = (c : ResidueField _)) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap R E))) (↑(-μ) : WithTop ℚ) := by
  let x := φ (FactorCover.B f (m+1) (n+1)) ^ L
  have hx : w x = ↑(A : ℚ) := by
    dsimp only [x]
    rw [w.map_pow, hb, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
    field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (show L ≠ 0 by omega)]
  have holdR (r : R) (hr : algebraMap R E r ≠ 0) :
      ∃ z : ℤ, w (algebraMap R E r) = ↑(z : ℚ) := by
    rw [IsScalarTower.algebraMap_apply R K E] at hr ⊢
    exact hold _ (fun hz => hr (by rw [hz, map_zero]))
  obtain ⟨grid,bound⟩ := corrected_row_bounds w hp hd hold x a δ hx hδ horder hgain hloss hsep
  exact wild_greatest_new_order (K := K) w f m n hdeg hL hd hcop φ haff holdR hμ hstep hroom hb hc
    grid bound

/-- The old pole and its corrected coordinate determine bounds on every wild row. -/
theorem expansion_bounds_of_wild_pole {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ)) (f : R) {m n p L h : ℕ}
    (hp : p.Prime) (hL : L.Prime) (hpL : p < L) (hh : 0 < h) (hhL : h < L)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hdeg : m+n = p*L)
    (hcop : (p*L).Coprime n) (φ : FactorCover.Ring f m n →ₐ[R] E)
    (hold : ∀ k : K, k ≠ 0 → ∃ t : ℤ, w (algebraMap K E k) = ↑(t : ℚ))
    (hf : w (algebraMap R E f) = ↑(-((p : ℚ)*h)))
    (a : K) (δ : E) (hδ : φ (FactorCover.B f m n) ^ L - algebraMap K E a = δ)
    {s : ℤ} (horder : w δ = ↑((s : ℚ) / p))
    {loss : ℚ} (hgain : (s : ℚ)/p = -((n : ℚ)*h)+loss) (hloss : 0 ≤ loss)
    (hroom : ((p-1 : ℕ) : ℚ)*loss ≤ ((L : ℚ)/2-1)*((n : ℚ)*h/L))
    (hsep : IsCoprime (p : ℤ) s ∨
      ∃ (z : K) (u : (AddValuation.toValuation w).valuationSubring)
        (c : oldResidues K (AddValuation.toValuation w)),
        δ = algebraMap K E z * (u : E) ∧
        (∀ b : oldResidues K _, b ^ p ≠ c) ∧ residue _ u ^ p = (c : ResidueField _)) :
    WildExpansionBounds K w p L (φ (FactorCover.B f m n)) (φ (FactorCover.C f m n))
      (-((n : ℤ)*h)) ((n : ℚ)*h/L) (((p-1 : ℕ) : ℚ)*loss) := by
  let b := FactorCover.B f m n
  let c := FactorCover.C f m n
  have hbc : φ b * φ c = algebraMap R E f := by
    rw [← map_mul, FactorCover.mul_coordinates, φ.commutes]
  have hrel : φ b ^ m + φ c ^ n = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hh' : (0 : ℚ) < h := by exact_mod_cast hh
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL.pos
  obtain ⟨hb, hc⟩ := FactorCover.factor_orders w hm hn hrel
    (neg_lt_zero.mpr (mul_pos hp' hh')) (hbc ▸ hf)
  have heq : (m : ℚ) + n = (p : ℚ)*L := by exact_mod_cast hdeg
  have hval (j : ℕ) : (j : ℚ)*(-(p*h))/(m+n) = -((j : ℚ)*h)/L := by
    rw [heq]
    field_simp [hp'.ne', hL'.ne']
  rw [hval] at hb hc
  have hnat : L.Coprime (p*(n*h)) := Nat.Coprime.mul_right
    (hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos hpL))
    ((Nat.coprime_mul_iff_left.mp hcop).2.mul_right
      (hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hhL)))
  have hcopZ : IsCoprime (L : ℤ) ((p : ℤ) * -((n : ℤ)*h)) := by
    simpa only [Nat.cast_mul, mul_neg] using hnat.isCoprime.neg_right
  have hμ : 0 ≤ (n : ℚ)*h/L := by positivity
  have hcle : w (φ c) ≤ (↑(-((n : ℚ)*h/L)) : WithTop ℚ) := by
    rw [hc, WithTop.coe_le_coe, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hnm) hh'.le) hL'.le
  have hraw : w (φ b) = (↑(((-((n : ℤ)*h) : ℤ) : ℚ)/L) : WithTop ℚ) := by
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using hb
  have hx : w ((φ b)^L) = ↑((-((n : ℤ)*h) : ℤ) : ℚ) := by
    rw [w.map_pow, hraw, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
    field_simp
  have hgain' : (s : ℚ)/p = ((-((n : ℤ)*h) : ℤ) : ℚ)+loss := by
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using hgain
  obtain ⟨grid,bound⟩ := corrected_row_bounds w hp hp.ne_zero hold ((φ b)^L) a δ hx hδ horder
    hgain' hloss (hsep.imp_left fun h => ⟨rfl,h⟩)
  refine ⟨hcopZ,hraw,?_,hcle,hμ,hroom,grid,bound⟩
  push_cast
  ring

/-- Apply the row bounds to an affine cover whose old coefficients have
nonpositive order. -/
theorem WildExpansionBounds.greatest_new_order {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    {w : AddValuation E (WithTop ℚ)} {f : R} {m n p L : ℕ} {A : ℤ} {ν loss : ℚ}
    (hm : 0 < m) (hn : 0 < n) (hdeg : m+n = p*L) (hp : p ≠ 0) (hL : 1 < L)
    (φ : FactorCover.Ring f m n →ₐ[R] E)
    (haff : ∀ r : R, algebraMap R E r ≠ 0 → w (algebraMap R E r) ≤ 0)
    (hold : ∀ k : K, k ≠ 0 → ∃ t : ℤ, w (algebraMap K E k) = ↑(t : ℚ))
    (H : WildExpansionBounds K w p L (φ (FactorCover.B f m n)) (φ (FactorCover.C f m n))
      A ν loss) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap R E))) (↑(-ν) : WithTop ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have holdR (r : R) (hr : algebraMap R E r ≠ 0) :
      ∃ z : ℤ, w (algebraMap R E r) = ↑(z : ℚ) := by
    rw [IsScalarTower.algebraMap_apply R K E] at hr ⊢
    exact hold _ (fun hz => hr (by rw [hz, map_zero]))
  exact wild_greatest_new_order (K := K) w f m n (by omega) hL hp H.coprime φ haff holdR
    H.step_nonneg H.step_eq H.room H.first H.second_le H.grid H.term_le

/-- Specialization to a pole of order `p*h` and a balanced split of degree
`p*L`. The equations of the cover give both raw coordinate orders. The
remaining local inputs describe the order and first nonzero coefficient
of the corrected coordinate. -/
theorem greatest_new_order_of_wild_pole {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ)) (f : R) {m n p L h : ℕ}
    (hp : p.Prime) (hL : L.Prime) (hpL : p < L) (hh : 0 < h) (hhL : h < L)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hdeg : m+n = p*L)
    (hcop : (p*L).Coprime n) (φ : FactorCover.Ring f m n →ₐ[R] E)
    (haff : ∀ r : R, algebraMap R E r ≠ 0 → w (algebraMap R E r) ≤ 0)
    (hold : ∀ k : K, k ≠ 0 → ∃ t : ℤ, w (algebraMap K E k) = ↑(t : ℚ))
    (hf : w (algebraMap R E f) = ↑(-((p : ℚ)*h)))
    (a : K) (δ : E) (hδ : φ (FactorCover.B f m n) ^ L - algebraMap K E a = δ)
    {s : ℤ} (horder : w δ = ↑((s : ℚ) / p))
    {loss : ℚ} (hgain : (s : ℚ)/p = -((n : ℚ)*h)+loss) (hloss : 0 ≤ loss)
    (hroom : ((p-1 : ℕ) : ℚ)*loss ≤ ((L : ℚ)/2-1)*((n : ℚ)*h/L))
    (hsep : IsCoprime (p : ℤ) s ∨
      ∃ (z : K) (u : (AddValuation.toValuation w).valuationSubring)
        (c : oldResidues K (AddValuation.toValuation w)),
        δ = algebraMap K E z * (u : E) ∧
        (∀ b : oldResidues K _, b ^ p ≠ c) ∧ residue _ u ^ p = (c : ResidueField _)) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap R E)))
      (↑(-((n : ℚ)*h/L)) : WithTop ℚ) := by
  exact (expansion_bounds_of_wild_pole w f hp hL hpL hh hhL hm hn hnm hdeg hcop φ hold hf
    a δ hδ horder hgain hloss hroom hsep).greatest_new_order hm hn hdeg hp.ne_zero hL.one_lt φ haff hold

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
