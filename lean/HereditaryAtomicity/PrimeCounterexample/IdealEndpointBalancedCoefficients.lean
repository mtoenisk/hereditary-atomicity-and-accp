import HereditaryAtomicity.PrimeCounterexample.BalancedWildGroup
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

/-! # The balanced signed basis with coefficients in an ideal

Divide the finite coefficient vector by a nonzero coefficient of greatest
additive order. Each normalized coefficient has order at most zero. The wild
change-of-basis estimate applies to this list independently of the subring
that its coefficients generate.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open CharTwoCounterexample

private theorem wild_array_nonpos {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {b c : E} {f : K} (hbc : b*c=algebraMap K E f)
    (m n : ℕ) {p L d : ℕ} (hdeg : p*L=m+n+2) (hd : d ≠ 0) {A : ℤ}
    (hcop : IsCoprime (L : ℤ) ((d : ℤ)*A)) {ν loss : ℚ} (hν : 0 ≤ ν)
    (hb : w b = ↑((A : ℚ)/L)) (hb' : w b ≤ ↑(-ν)) (hc : w c ≤ ↑(-ν))
    (hroom : loss ≤ ((L:ℚ)/2-1)*ν)
    (hgrid : ∀ u : Fin p → K, (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≠ 0 →
      ∃ z : ℤ, w (∑ j, algebraMap K E (u j)*(b^L)^j.val) = ↑((z : ℚ)/d))
    (hloss : ∀ (u : Fin p → K) (k : Fin p),
      w (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≤
        w (algebraMap K E (u k)*(b^L)^k.val) + ↑loss)
    (a : Fin (m+2) ⊕ Fin n → K) (hcoef : ∀ j, a j ≠ 0 → w (algebraMap K E (a j)) ≤ 0)
    (hsum : (∑ j, algebraMap K E (a j)*FactorCover.powers b c m n j) ≠ 0) :
    w (∑ j, algebraMap K E (a j)*FactorCover.powers b c m n j) ≤ 0 := by
  classical
  let σ := signedBasisIndex m n hdeg
  let g (j : Fin (p*L)) := a (σ j)*f^(n-j.val)
  let raw (j) := algebraMap K E (a j)*FactorCover.powers b c m n j
  let term (j : Fin (p*L)) := b^(-(n:ℤ)+j.val)*algebraMap K E (g j)
  have hb0 := w.ne_top_iff.mp (hb.trans_ne WithTop.coe_ne_top)
  have hterm (j) : term j = raw (σ j) := signed_basis_term m n hdeg a hb0 hbc j
  have he : ∑ j, term j = ∑ j, raw j := by simp_rw [hterm]; exact σ.sum_comp raw
  change w (∑ j, raw j) ≤ 0
  rw [← he]
  by_cases hnew : ∃ j, g j ≠ 0 ∧ -(n:ℤ)+j.val ≠ 0
  · have hraw (j) (hj : g j ≠ 0) :
        w (term j) ≤ (↑(-|((-(n:ℤ)+(j.val:ℤ):ℤ):ℚ)| * ν) : WithTop ℚ) := by
      rw [hterm]
      exact affine_slot_order w hb' hc m n hdeg a j (hcoef _ (left_ne_zero_of_mul hj))
    apply (signed_expansion_bound w hd hcop hb (-(n:ℤ)) g hν hroom hgrid hloss hraw hnew).trans
    exact_mod_cast neg_nonpos.mpr hν
  · let j₀ : Fin (p*L) := ⟨n,by omega⟩
    have hsum' : ∑ j, term j = algebraMap K E (a (σ j₀)) := by
      rw [Finset.sum_eq_single j₀]
      · simp [term, g, j₀]
      · intro j _ hne
        have hval : -(n:ℤ)+(j.val:ℤ) ≠ 0 := by
          intro h
          exact hne (Fin.ext (show j.val=n by omega))
        have hg : g j = 0 := by by_contra h; exact hnew ⟨j,h,hval⟩
        simp [term,hg]
      · simp
    rw [hsum']
    apply hcoef
    intro h
    apply hsum
    rw [← show ∑ j, term j = _ from he, hsum', h, map_zero]

/-- A uniform additive order ceiling for arbitrary nonzero coefficients is
also a ceiling for the nonzero sum. Both wild residue cases enter through the
single-row denominator and correction-loss estimates. -/
theorem wild_array_order_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ)) {b c : E} {f : K} (hbc : b*c=algebraMap K E f)
    (m n : ℕ) {p L d : ℕ} (hdeg : p*L=m+n+2) (hd : d ≠ 0) {A : ℤ}
    (hcop : IsCoprime (L : ℤ) ((d : ℤ)*A)) {ν loss : ℚ} (hν : 0 ≤ ν)
    (hb : w b = ↑((A : ℚ)/L)) (hb' : w b ≤ ↑(-ν)) (hc : w c ≤ ↑(-ν))
    (hroom : loss ≤ ((L:ℚ)/2-1)*ν)
    (hgrid : ∀ u : Fin p → K, (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≠ 0 →
      ∃ z : ℤ, w (∑ j, algebraMap K E (u j)*(b^L)^j.val) = ↑((z : ℚ)/d))
    (hloss : ∀ (u : Fin p → K) (k : Fin p),
      w (∑ j, algebraMap K E (u j)*(b^L)^j.val) ≤
        w (algebraMap K E (u k)*(b^L)^k.val) + ↑loss)
    (a : Fin (m+2) ⊕ Fin n → K) (C : ℚ) (ha : ∀ j, a j ≠ 0 → w (algebraMap K E (a j)) ≤ ↑C)
    (hsum : (∑ j, algebraMap K E (a j)*FactorCover.powers b c m n j) ≠ 0) :
    w (∑ j, algebraMap K E (a j)*FactorCover.powers b c m n j) ≤ ↑C := by
  classical
  let S := Finset.univ.filter (fun j => a j ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    have hzero (j) : a j = 0 := by by_contra hj; exact h ⟨j,by simp [S,hj]⟩
    simp [hzero] at hsum
  obtain ⟨k,hk,hgreat⟩ := S.exists_max_image (fun i => w (algebraMap K E (a i))) hs
  have hak : a k ≠ 0 := (Finset.mem_filter.mp hk).2
  let t := algebraMap K E (a k)
  have ht : t ≠ 0 := (map_ne_zero _).mpr hak
  let g (i) := a i / a k
  have hg (i) : t * algebraMap K E (g i) = algebraMap K E (a i) := by
    rw [← map_mul, mul_div_cancel₀ _ hak]
  have hprod : t * (∑ i, algebraMap K E (g i)*FactorCover.powers b c m n i) =
      ∑ i, algebraMap K E (a i)*FactorCover.powers b c m n i := by
    simp_rw [Finset.mul_sum, ← mul_assoc, hg]
  have hcoef (j) (hj : g j ≠ 0) : w (algebraMap K E (g j)) ≤ 0 := by
    have hne : a j ≠ 0 := fun hz => hj (by simp [g,hz])
    have hle := hgreat j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    apply (WithTop.add_le_add_iff_left (w.ne_top_iff.mpr ht)).mp
    rw [← w.map_mul, hg, add_zero]
    exact hle
  have hnon := right_ne_zero_of_mul (hprod.trans_ne hsum)
  have hval := wild_array_nonpos w hbc m n hdeg hd hcop hν hb hb' hc hroom hgrid hloss g hcoef hnon
  rw [← hprod, w.map_mul]
  exact (add_le_add (ha k hak) hval).trans_eq (add_zero _)

/-- A member of the extended ideal expands with all its signed powers
having coefficients in the original ideal. The sum is in the given generic
field, including when the affine source is represented by an algebra map. -/
theorem exists_ideal_coefficients {R E : Type*} [CommRing R]
    [Field E] [Algebra R E] (J : Ideal R) (f : R) (m n : ℕ)
    (φ : FactorCover.Ring f (m+1) (n+1) →ₐ[R] E)
    (z : FactorCover.Ring f (m+1) (n+1)) (hz : z ∈ J.map (algebraMap R _)) :
    ∃ a : Fin (m+2) ⊕ Fin n → R, (∀ i, a i ∈ J) ∧
      ∑ i, algebraMap R E (a i)*FactorCover.powers
        (φ (FactorCover.B f (m+1) (n+1))) (φ (FactorCover.C f (m+1) (n+1))) m n i = φ z := by
  let B := FactorCover.basis f m n
  refine ⟨fun i => B.repr z i, ?_, ?_⟩
  · intro i
    have h := IdealEndpointGap.coefficient_mem_of_mem_extended J ⊤ (B.coord i) (fun _ => trivial) hz
    simpa only [Ideal.mul_top, Module.Basis.coord_apply] using h
  · have h := congrArg φ (B.sum_repr z)
    rw [map_sum] at h
    convert h using 1
    apply Finset.sum_congr rfl
    rintro (i|j) _ <;> simp [B, FactorCover.powers, Algebra.smul_def]

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
