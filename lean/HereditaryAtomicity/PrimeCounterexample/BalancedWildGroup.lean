import HereditaryAtomicity.CharTwoCounterexample.FactorCoverBound
import HereditaryAtomicity.CharTwoCounterexample.FactorCover
import HereditaryAtomicity.PrimeCounterexample.BalancedInfinity
import Mathlib.Algebra.BigOperators.Fin

/-! # Signed exponent groups in the wild balanced cover

In the signed basis of a cover of degree `p*L`, exponents in the same
residue class modulo `L` are spaced by `L`. Two occupied slots in a
group therefore include one at distance at least `L/2` from zero. This
absorbs the loss from changing the power basis inside the group.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample

/-- Reindex consecutive slots by their residue and quotient modulo `L`. -/
theorem sum_by_signed_groups {M : Type*} [AddCommMonoid M] {p L : ℕ}
    (t : Fin (p*L) → M) :
    ∑ j, t j = ∑ i : Fin L, ∑ k : Fin p, t (finProdFinEquiv (k,i)) := by
  rw [← finProdFinEquiv.sum_comp t, Fintype.sum_prod_type, Finset.sum_comm]

/-- Among two distinct occupied slots in a fixed residue class at least
one has signed exponent of absolute value at least half the period. -/
theorem half_period_le_abs_slot {p L : ℕ} (s : ℤ) {j k : Fin p} (hjk : j ≠ k) :
    (L : ℚ)/2 ≤ |((s + (j : ℤ)*L : ℤ) : ℚ)| ∨
      (L : ℚ)/2 ≤ |((s + (k : ℤ)*L : ℤ) : ℚ)| := by
  push_cast
  have gap {j k : Fin p} (hlt : j < k) :
      s + (j : ℚ)*L + L ≤ s + (k : ℚ)*L := by
    have hk : (j : ℚ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) L)]
  by_contra! h
  obtain ⟨hj₁, hj₂⟩ := abs_lt.mp h.1
  obtain ⟨hk₁, hk₂⟩ := abs_lt.mp h.2
  rcases lt_or_gt_of_ne hjk with h | h
  · linarith [gap h]
  · linarith [gap h]

/-- A common fixed loss in the order of each group still gives the sharp
bound for every array with an occupied nonconstant slot. The denominator
`d` can be one or the residue characteristic. -/
theorem signed_group_affine_bound {E : Type*} [Field E] (w : AddValuation E (WithTop ℚ))
    {p L d : ℕ} (hd : d ≠ 0) {a : ℤ} (hc : IsCoprime (L : ℤ) ((d : ℤ)*a))
    (shift : ℚ) (first : Fin L → ℤ) (T : Fin L → Fin p → E) {μ loss : ℚ}
    (hμ : 0 ≤ μ) (hroom : loss ≤ ((L : ℚ)/2 - 1)*μ)
    (hclass : ∀ i, (∑ k, T i k) ≠ 0 → ∃ z : ℤ,
      w (∑ k, T i k) = ↑(shift + ((i.val : ℚ)*a/L + z/(d : ℚ))))
    (hraw : ∀ i k, T i k ≠ 0 →
      w (T i k) ≤ (↑(-|((first i + (k : ℤ)*L : ℤ) : ℚ)| *μ) : WithTop ℚ))
    (hgroup : ∀ i k, T i k ≠ 0 → w (∑ l, T i l) ≤ w (T i k) + ↑loss)
    {i : Fin L} {k : Fin p} (hT : T i k ≠ 0) (hexp : first i + (k : ℤ)*L ≠ 0) :
    w (∑ j, ∑ l, T j l) ≤ (↑(-μ) : WithTop ℚ) := by
  classical
  apply (signed_sum_order_le w hd hc shift (fun j => ∑ l, T j l) Finset.univ
    (fun j _ => hclass j) (Finset.mem_univ i)).trans
  by_cases single : ∀ j, j ≠ k → T i j = 0
  · rw [Finset.sum_eq_single k (fun j _ hj => single j hj) (by simp)]
    have hzk : (1 : ℤ) ≤ |first i + (k : ℤ)*L| := Int.add_one_le_iff.mpr (abs_pos.mpr hexp)
    have habs : (1 : ℚ) ≤ |((first i + (k : ℤ)*L : ℤ) : ℚ)| := by exact_mod_cast hzk
    exact (hraw i k hT).trans (WithTop.coe_le_coe.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right habs hμ]))
  · push Not at single
    obtain ⟨j, hj, hjnz⟩ := single
    have long {l : Fin p} (hnz : T i l ≠ 0)
        (hl : (L : ℚ)/2 ≤ |((first i + (l : ℤ)*L : ℤ) : ℚ)|) :
        w (∑ u, T i u) ≤ (↑(-μ) : WithTop ℚ) := by
      apply (hgroup i l hnz).trans
      apply (add_le_add_left (hraw i l hnz) _).trans
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      nlinarith [mul_le_mul_of_nonneg_right hl hμ]
    exact (half_period_le_abs_slot (L := L) (first i) hj).elim (long hjnz) (long hT)

/-- If the smaller child's size has a positive uniform lower bound, every
fixed loss is absorbed for all sufficiently large auxiliary periods. -/
theorem eventually_signed_group_room {μ₀ : ℚ} (hμ₀ : 0 < μ₀) (loss : ℚ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ μ : ℚ, μ₀ ≤ μ → loss ≤ ((L : ℚ)/2 - 1)*μ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2*(loss/μ₀+1))
  refine ⟨max 2 N, fun L hL μ hμ => ?_⟩
  have h₂ : (2 : ℚ) ≤ L := by exact_mod_cast (le_max_left 2 N).trans hL
  have hN' : (N : ℚ) ≤ L := by exact_mod_cast (le_max_right 2 N).trans hL
  have hlt : loss/μ₀ < (L : ℚ)/2-1 := by linarith
  exact ((div_lt_iff₀ hμ₀).mp hlt).le.trans (mul_le_mul_of_nonneg_left hμ (by linarith))

/-- For the prescribed balanced exponents the actual smaller pole size
absorbs the correction loss for every sufficiently large prime `L`. -/
theorem eventually_balanced_loss_room {p : ℕ} (hp : p.Prime) {H : ℚ} (hH : 0 < H)
    (loss : ℚ) : ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      loss ≤ ((L : ℚ)/2 - 1)*((smallExponent p L : ℚ)*H/(p*L)) := by
  obtain ⟨N, hN⟩ := eventually_signed_group_room (show 0 < H/3 by positivity) loss
  refine ⟨max N 7, fun L hL hprime => hN L ((le_max_left N 7).trans hL) _ ?_⟩
  have hlarge : 6 < L := by omega
  have hden : (0 : ℚ) < p*L := by have := hp.pos; positivity
  have hn : (p : ℚ)*L < 3*smallExponent p L := by
    exact_mod_cast (smallExponent_spec hp hprime hlarge).2.2.1
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_right hn.le hH.le]

/-- Combine the polynomial estimate inside one row with the separation of
rows. The coefficients can include old powers of the input from negative
signed slots. -/
theorem signed_expansion_bound {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {b : E} {p L d : ℕ} {A : ℤ}
    (hd : d ≠ 0) (hc : IsCoprime (L : ℤ) ((d : ℤ)*A))
    (hb : w b = ↑((A : ℚ)/L)) (s : ℤ) (g : Fin (p*L) → K) {μ loss : ℚ}
    (hμ : 0 ≤ μ) (hroom : loss ≤ ((L : ℚ)/2 - 1)*μ)
    (hgrid : ∀ u : Fin p → K, (∑ k, algebraMap K E (u k)*(b^L)^k.val) ≠ 0 →
      ∃ z : ℤ, w (∑ k, algebraMap K E (u k)*(b^L)^k.val) = ↑((z : ℚ)/d))
    (hloss : ∀ (u : Fin p → K) (k : Fin p),
      w (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≤
        w (algebraMap K E (u k)*(b^L)^k.val) + ↑loss)
    (hraw : ∀ j, g j ≠ 0 → w (b^(s+(j.val : ℤ))*algebraMap K E (g j)) ≤
      (↑(-|((s+(j.val : ℤ) : ℤ) : ℚ)| *μ) : WithTop ℚ))
    (hnew : ∃ j, g j ≠ 0 ∧ s+(j.val : ℤ) ≠ 0) :
    w (∑ j, b^(s+(j.val : ℤ))*algebraMap K E (g j)) ≤ (↑(-μ) : WithTop ℚ) := by
  classical
  have hb0 := w.ne_top_iff.mp (hb.trans_ne WithTop.coe_ne_top)
  let pos (i : Fin L) (k : Fin p) : Fin (p*L) := finProdFinEquiv (k,i)
  let r (j : Fin (p*L)) := b^(s+(j.val : ℤ))*algebraMap K E (g j)
  let t (i : Fin L) (k : Fin p) := algebraMap K E (g (pos i k))*(b^L)^k.val
  let u (i : Fin L) := b^(s+(i.val : ℤ))
  have he (i : Fin L) (k : Fin p) : s+((pos i k).val : ℤ) =
      s+(i.val : ℤ)+(k.val : ℤ)*L := by
    change s + ((i.val + L*k.val : ℕ) : ℤ) = _
    push_cast
    ring
  have hterm (i : Fin L) (k : Fin p) : r (pos i k) = u i * t i k := by
    dsimp only [r, u, t]
    rw [he, zpow_add₀ hb0, mul_comm (k.val : ℤ), zpow_mul, zpow_natCast, zpow_natCast]
    ring
  have hrow (i : Fin L) : ∑ k, r (pos i k) = u i * ∑ k, t i k := by
    simp only [hterm, Finset.mul_sum]
  have hu (i : Fin L) : w (u i) = ↑(((s : ℚ)*A/L)+(i.val : ℚ)*A/L) := by
    dsimp only [u]
    rw [signed_power_order w hb, WithTop.coe_inj]
    push_cast
    ring
  obtain ⟨j, hj, hjexp⟩ := hnew
  obtain ⟨⟨k,i⟩, hjpos⟩ := finProdFinEquiv.surjective j
  change pos i k = j at hjpos
  subst j
  change w (∑ j, r j) ≤ _
  rw [sum_by_signed_groups r]
  apply signed_group_affine_bound (i := i) (k := k) w hd hc ((s : ℚ)*A/L) (fun i => s+i.val)
    (fun i k => r (pos i k)) hμ hroom
  · intro i hi
    rw [hrow] at hi ⊢
    have hne := right_ne_zero_of_mul hi
    obtain ⟨v, hv⟩ := hgrid (fun k => g (pos i k)) hne
    refine ⟨v, ?_⟩
    rw [w.map_mul, hu, show w (∑ k, t i k) = ↑((v : ℚ)/d) from hv, ← WithTop.coe_add]
    simp only [add_assoc]
  · intro i k hr
    rw [← he]
    exact hraw _ (by intro hz; simp [r, hz] at hr)
  · intro i k _
    rw [hrow, hterm, w.map_mul, w.map_mul, add_assoc]
    exact add_le_add_right (hloss (fun k => g (pos i k)) k) _
  · exact mul_ne_zero (zpow_ne_zero _ hb0) ((map_ne_zero (algebraMap K E)).mpr hj)
  · simpa only [← he] using hjexp

/-- In order of increasing signed exponent, the slots with negative exponent
are the nonzero powers of the second child. -/
def signedBasisIndex (m n : ℕ) {N : ℕ} (hN : N = m+n+2) :
    Fin N ≃ Fin (m+2) ⊕ Fin n where
  toFun j := if hj : j.val < n then .inr ⟨n-1-j.val, by omega⟩
    else .inl ⟨j.val-n, by have := j.isLt; omega⟩
  invFun
    | .inl i => ⟨i.val+n, by have := i.isLt; omega⟩
    | .inr k => ⟨n-1-k.val, by have := k.isLt; omega⟩
  left_inv j := by
    by_cases h : j.val < n <;> simp only [h, dite_true, dite_false] <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    rintro (i | k)
    · simp only [dite_eq_right (show ¬ i.val+n < n by omega)]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · simp only [dite_eq_left (show n-1-k.val < n by have := k.isLt; omega)]
      congr 1
      apply Fin.ext
      dsimp
      have := k.isLt
      omega

/-- Clearing the negative power of the first child recovers the corresponding
signed basis term of the actual cover. -/
theorem signed_basis_term {K E : Type*} [Field K] [Field E] [Algebra K E]
    (m n : ℕ) {N : ℕ} (hN : N = m+n+2) (c₀ : Fin (m+2) ⊕ Fin n → K)
    {b c : E} {f : K} (hb : b ≠ 0) (hbc : b*c = algebraMap K E f) (j : Fin N) :
    b^(-(n : ℤ)+(j.val : ℤ)) *
        algebraMap K E (c₀ (signedBasisIndex m n hN j)*f^(n-j.val)) =
      algebraMap K E (c₀ (signedBasisIndex m n hN j)) *
        FactorCover.powers b c m n (signedBasisIndex m n hN j) := by
  rw [map_mul, map_pow, ← hbc, mul_pow]
  by_cases hj : j.val < n
  · have he : -(n : ℤ)+j.val = -((n-j.val : ℕ) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast]
    simp only [signedBasisIndex, Equiv.coe_fn_mk, hj, dite_true, FactorCover.powers]
    rw [show n-1-j.val+1 = n-j.val by omega]
    field_simp
  · have he : -(n : ℤ)+j.val = ((j.val-n : ℕ) : ℤ) := by omega
    simp [signedBasisIndex, hj, he, FactorCover.powers, show n-j.val = 0 by omega, mul_comm]

/-- A single occupied signed basis slot has the pole contributed by its
child exponent when its old scalar has nonpositive order. -/
theorem affine_slot_order {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {b c : E} {μ : ℚ} (hb : w b ≤ ↑(-μ))
    (hc : w c ≤ ↑(-μ)) (m n : ℕ) {N : ℕ} (hN : N = m+n+2)
    (c₀ : Fin (m+2) ⊕ Fin n → K) (j : Fin N)
    (ha : w (algebraMap K E (c₀ (signedBasisIndex m n hN j))) ≤ 0) :
    w (algebraMap K E (c₀ (signedBasisIndex m n hN j)) *
      FactorCover.powers b c m n (signedBasisIndex m n hN j)) ≤
      (↑(-|((-(n : ℤ)+(j.val : ℤ) : ℤ) : ℚ)| * μ) : WithTop ℚ) := by
  by_cases hj : j.val < n
  · have habs : |((-(n : ℤ)+(j.val : ℤ) : ℤ) : ℚ)| = ((n-1-j.val+1 : ℕ) : ℚ) := by
      rw [← Int.cast_abs, abs_of_nonpos (by omega : -(n : ℤ)+j.val ≤ 0)]
      exact_mod_cast (show -(-(n : ℤ)+j.val) = ((n-1-j.val+1 : ℕ) : ℤ) by omega)
    rw [habs]
    convert affine_monomial_order_le w ha hc (n-1-j.val+1) using 1
    simp [signedBasisIndex, hj, FactorCover.powers]
  · have habs : |((-(n : ℤ)+(j.val : ℤ) : ℤ) : ℚ)| = ((j.val-n : ℕ) : ℚ) := by
      rw [← Int.cast_abs, abs_of_nonneg (by omega : 0 ≤ -(n : ℤ)+j.val)]
      exact_mod_cast (show -(n : ℤ)+j.val = ((j.val-n : ℕ) : ℤ) by omega)
    rw [habs]
    convert affine_monomial_order_le w ha hb (j.val-n) using 1
    simp [signedBasisIndex, hj, FactorCover.powers]

/-- The first child attains the greatest valuation of an affine element
outside the old ring. The two local inputs concern polynomials of degree
less than `p` in a single `L`th power of the first child. -/
theorem wild_greatest_new_order {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ)) (f : R) (m n : ℕ) {p L d : ℕ}
    (hdeg : p*L = m+n+2) (hL : 1 < L) (hd : d ≠ 0) {A : ℤ}
    (hcop : IsCoprime (L : ℤ) ((d : ℤ)*A))
    (φ : FactorCover.Ring f (m+1) (n+1) →ₐ[R] E)
    (haff : ∀ r : R, algebraMap R E r ≠ 0 → w (algebraMap R E r) ≤ 0)
    (hold : ∀ r : R, algebraMap R E r ≠ 0 → ∃ z : ℤ, w (algebraMap R E r) = ↑(z : ℚ))
    {μ loss : ℚ} (hμ : 0 ≤ μ) (ht : (A : ℚ)/L = -μ)
    (hroom : loss ≤ ((L : ℚ)/2 - 1)*μ)
    (hb : w (φ (FactorCover.B f (m+1) (n+1))) = ↑((A : ℚ)/L))
    (hc : w (φ (FactorCover.C f (m+1) (n+1))) ≤ ↑(-μ))
    (hgrid : ∀ u : Fin p → K,
      (∑ k, algebraMap K E (u k)*(φ (FactorCover.B f (m+1) (n+1))^L)^k.val) ≠ 0 →
      ∃ z : ℤ, w (∑ k, algebraMap K E (u k)*(φ (FactorCover.B f (m+1) (n+1))^L)^k.val) =
        ↑((z : ℚ)/d))
    (hloss : ∀ (u : Fin p → K) (k : Fin p),
      w (∑ j, algebraMap K E (u j)*(φ (FactorCover.B f (m+1) (n+1))^L)^j.val) ≤
        w (algebraMap K E (u k)*(φ (FactorCover.B f (m+1) (n+1))^L)^k.val) + ↑loss) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap R E))) (↑(-μ) : WithTop ℚ) := by
  classical
  let b := FactorCover.B f (m+1) (n+1)
  let c := FactorCover.C f (m+1) (n+1)
  have hb0 : φ b ≠ 0 := w.ne_top_iff.mp (hb.trans_ne WithTop.coe_ne_top)
  have hbc : φ b * φ c = algebraMap R E f := by
    rw [← map_mul, FactorCover.mul_coordinates, φ.commutes]
  have hbc' : φ b * φ c = algebraMap K E (algebraMap R K f) := by
    rw [← IsScalarTower.algebraMap_apply R K E, hbc]
  have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hbnew : φ b ∉ Set.range (algebraMap R E) := by
    rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := hold r (hr ▸ hb0)
    have hz' : (z : ℚ) = A/L := WithTop.coe_inj.mp (hz.symm.trans (hr ▸ hb))
    have hsep := FactorCover.separated_rational_classes (i := (0 : ℤ)) (j := 1)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_right_right)
      (show (L : ℚ) * (A/L) = A by field_simp) (by decide) (by simpa using hL) z 0
    exact hsep (by simpa using hz')
  refine ⟨⟨φ b, ⟨⟨b, rfl⟩, hbnew⟩, ht ▸ hb⟩, ?_⟩
  rintro _ ⟨x, ⟨⟨y, rfl⟩, hnew⟩, rfl⟩
  have hspan := FactorCover.span_powers f b c m n (FactorCover.mul_coordinates ..)
    (FactorCover.add_powers ..) (FactorCover.adjoin_coordinates ..)
  have hy : y ∈ Submodule.span R (Set.range (FactorCover.powers b c m n)) := by rw [hspan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
  let σ := signedBasisIndex m n hdeg
  let aK := fun j => algebraMap R K (a j)
  let g (j : Fin (p*L)) := aK (σ j)*(algebraMap R K f)^(n-j.val)
  let raw (j : Fin (m+2) ⊕ Fin n) := algebraMap R E (a j)*FactorCover.powers (φ b) (φ c) m n j
  have hsum : ∑ j, raw j = φ y := by
    rw [← ha, map_sum]
    apply Finset.sum_congr rfl
    rintro (i|j) _ <;> simp [Algebra.smul_def, raw, FactorCover.powers]
  have hterm (j : Fin (p*L)) : (φ b)^(-(n : ℤ)+j.val)*algebraMap K E (g j) = raw (σ j) := by
    simpa only [g, aK, σ, raw, ← IsScalarTower.algebraMap_apply R K E] using
      signed_basis_term m n hdeg aK hb0 hbc' j
  have hsum' : ∑ j, (φ b)^(-(n : ℤ)+(j.val : ℤ))*algebraMap K E (g j) = φ y := by
    simp_rw [hterm]
    exact (σ.sum_comp raw).trans hsum
  rw [← hsum']
  apply signed_expansion_bound w hd hcop hb (-(n : ℤ)) g hμ hroom hgrid hloss
  · intro j hj
    rw [hterm]
    have hcoeff : algebraMap R E (a (σ j)) ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R K E]
      exact (map_ne_zero (algebraMap K E)).mpr (left_ne_zero_of_mul hj)
    have h := affine_slot_order w (ht ▸ hb.le) hc m n hdeg aK j
      (by simpa only [aK, σ, ← IsScalarTower.algebraMap_apply R K E] using haff _ hcoeff)
    simpa only [aK, σ, raw, ← IsScalarTower.algebraMap_apply R K E] using h
  · by_contra! hall
    let iz : Fin (m+2) ⊕ Fin n := .inl 0
    apply hnew
    refine ⟨a iz, ?_⟩
    rw [← hsum, Finset.sum_eq_single iz]
    · simp [raw, iz, FactorCover.powers]
    · intro k _ hk
      obtain ⟨j, rfl⟩ := σ.surjective k
      have he : -(n : ℤ)+(j.val : ℤ) ≠ 0 := by
        intro h
        apply hk
        have hval : j.val = n := by omega
        simp [σ, signedBasisIndex, hval, iz]
      have hz : g j = 0 := by
        by_contra hj
        exact he (hall j hj)
      rw [← hterm, hz, map_zero, mul_zero]
    · simp

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
