import HereditaryAtomicity.PrimeCounterexample.BalancedWildGap
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidueField
import HereditaryAtomicity.PrimeCounterexample.BalancedWild

/-! # Corrected initial data at an actual prime of the balanced cover -/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsLocalRing IsDedekindDomain HereditaryAtomicity.CharTwoCounterexample

variable {A B K E : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [Field K] [Field E] [Algebra K E]
    [Algebra A K] [IsFractionRing A K] [Algebra A E] [IsScalarTower A K E]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

omit [IsDedekindDomain A] [Module.IsTorsionFree A B] [Algebra A E] [IsScalarTower A B E] in
private theorem normalized_pos_iff {x : E} :
    0 < FactorCover.normalizedBranchOrder A E w x ↔ w.valuation E x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [FactorCover.normalizedBranchOrder_apply w hx, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have he : (0 : ℚ) < w.asIdeal.ramificationIdx A := by exact_mod_cast w.asIdeal.ramificationIdx_pos A
  rw [lt_div_iff₀ he, zero_mul, neg_pos]
  have h := WithZero.log_lt_log ((w.valuation E).ne_zero_iff.mpr hx) one_ne_zero
  simpa using h

omit [IsDedekindDomain A] [Module.IsTorsionFree A B] [Algebra A E] [IsScalarTower A B E] in
private theorem normalized_nonneg_iff {x : E} :
    0 ≤ FactorCover.normalizedBranchOrder A E w x ↔ w.valuation E x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [FactorCover.normalizedBranchOrder_apply w hx, ← WithTop.coe_zero, WithTop.coe_le_coe]
  have he : (0 : ℚ) < w.asIdeal.ramificationIdx A := by exact_mod_cast w.asIdeal.ramificationIdx_pos A
  rw [le_div_iff₀ he, zero_mul, neg_nonneg]
  have h := WithZero.log_le_log ((w.valuation E).ne_zero_iff.mpr hx) one_ne_zero
  simpa using h

/-- A normalized corrected coordinate has, in the actual valuation ring used
by the affine size bound, a pth power equal to a non-Frobenius old residue. -/
theorem residue_witness_at_branch (p : ℕ) [hp : Fact p.Prime] {x : K} {y : E}
    (hx : v.valuation K x = 1)
    (hres : ∀ t : v.asIdeal.ResidueField, t^p ≠ boundaryResidue v hx.le)
    (hclose : w.valuation E (y^p - algebraMap K E x) < 1) :
    let W := (FactorCover.normalizedBranchOrder A E w).toValuation
    ∃ (u : W.valuationSubring) (c : oldResidues K W),
      (u : E) = y ∧ (∀ t : oldResidues K W, t^p ≠ c) ∧
        (residue _ u)^p = (c : ResidueField _) := by
  let W := (FactorCover.normalizedBranchOrder A E w).toValuation
  have hr (b : K) : w.valuation E (algebraMap K E b) = (v.valuation K b)^w.asIdeal.ramificationIdx A := by
    rw [← v.valuation_liesOver E w b, Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  have he := (w.asIdeal.ramificationIdx_pos A).ne'
  have hx' : w.valuation E (algebraMap K E x) = 1 := by rw [hr, hx, one_pow]
  have hyp := ((w.valuation E).map_eq_of_sub_lt (hclose.trans_eq hx'.symm)).trans hx'
  have hy : w.valuation E y ≤ 1 := (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).mp
    (by rw [← map_pow]; exact hyp.le)
  have hin (z : E) : W z ≤ 1 ↔ w.valuation E z ≤ 1 := normalized_nonneg_iff w
  have hsmall (z : E) : W z < 1 ↔ w.valuation E z < 1 := normalized_pos_iff w
  let u : W.valuationSubring := ⟨y, (hin _).mpr hy⟩
  let c₀ : W.valuationSubring := ⟨algebraMap K E x, (hin _).mpr hx'.le⟩
  let c : oldResidues K W := ⟨residue _ c₀, (mem_oldResidues_iff W _).mpr ⟨x, c₀.property, rfl⟩⟩
  have heq (s t : W.valuationSubring) :
      residue _ s = residue _ t ↔ W ((s:E)-(t:E)) < 1 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    rfl
  refine ⟨u, c, rfl, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, hbr⟩ := (mem_oldResidues_iff W _).mp t.property
    let b₀ : W.valuationSubring := ⟨algebraMap K E b, hb⟩
    have hroot : residue _ (b₀^p) = residue _ c₀ := by
      rw [map_pow, show residue _ b₀ = (t : ResidueField _) from hbr]
      exact congrArg Subtype.val ht
    have hnear := (hsmall _).mp ((heq _ _).mp hroot)
    change w.valuation E ((algebraMap K E b)^p - algebraMap K E x) < 1 at hnear
    rw [← map_pow, ← map_sub, hr, pow_lt_one_iff_of_nonneg zero_le he] at hnear
    have hble := (hin _).mp hb
    rw [hr, pow_le_one_iff_of_nonneg zero_le he] at hble
    have hbp : v.valuation K (b^p) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hble
    exact hres _ ((boundaryResidue_pow v hble p hbp).symm.trans
      (boundaryResidue_congr_of_close v hbp hx.le hnear))
  · change (residue _ u)^p = residue _ c₀
    rw [← map_pow]
    exact (heq _ _).mpr ((hsmall _).mpr hclose)

/-- The actual corrected coordinate has order equal to one pth of the
old powered error. The comparison and the correction both take place
before any choice of an affine expansion. -/
theorem corrected_order_at_branch (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {f a : K} {b c : E} {m n L : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hsum : m+n = p*L) (hprod : b*c = algebraMap K E f) (hrel : b^m+c^n=1)
    (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n-a^p) ^ (m+n)) :
    FactorCover.normalizedBranchOrder A E w (-(b^L)-algebraMap K E a) =
      (↑((-((WithZero.log (v.valuation K (f^n-a^p)) : ℤ) : ℚ)) / p) : WithTop ℚ) := by
  let y := -(b^L)-algebraMap K E a
  let d := f^n-a^p
  have hlt := coordinate_pow_lt_old v w hm hn hprod hrel hf hdom
  have hval : w.valuation E (y^p) = w.valuation E (algebraMap K E d) := by
    dsimp [y,d]
    rw [corrected_pow p hsum hprod hrel, ← map_pow, ← map_pow, ← map_sub]
    exact (w.valuation E).map_sub_eq_of_lt_left hlt
  have hnon : w.valuation E (algebraMap K E d) ≠ 0 := (zero_le.trans_lt hlt).ne'
  have hy : y ≠ 0 := fun hz => hnon (by rw [← hval, hz, zero_pow hp.out.ne_zero, map_zero])
  have hlog := congrArg WithZero.log hval
  rw [map_pow, ← v.valuation_liesOver E w d, WithZero.log_pow, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    Int.nsmul_eq_mul, Int.nsmul_eq_mul] at hlog
  change FactorCover.normalizedBranchOrder A E w y = _
  rw [FactorCover.normalizedBranchOrder_apply w hy, WithTop.coe_inj, div_eq_div_iff]
  · change -((WithZero.log (w.valuation E y) : ℤ) : ℚ) * p =
      -((WithZero.log (v.valuation K d) : ℤ) : ℚ) * w.asIdeal.ramificationIdx A
    exact_mod_cast (by linarith only [hlog] :
      -WithZero.log (w.valuation E y) * (p : ℤ) =
      -WithZero.log (v.valuation K d) * (w.asIdeal.ramificationIdx A : ℤ))
  · exact_mod_cast (w.asIdeal.ramificationIdx_pos A).ne'
  · exact_mod_cast hp.out.ne_zero

/-- At either wild branch, the powers in a row have controlled order
for every old coefficient array, including fractional coefficients. -/
theorem wild_expansion_bounds_at_prime {R : Type*} [CommRing R]
    [Algebra R K] [Algebra R E] [IsScalarTower R K E]
    (p : ℕ) [hp : Fact p.Prime] [CharP E p] (f : R) {m n L h : ℕ}
    (hL : L.Prime) (hpL : p < L) (hh : 0 < h) (hhL : h < L)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hsum : m+n = p*L)
    (hcop : (p*L).Coprime n)
    (hpole : 1 < v.valuation K (algebraMap R K f))
    (hH : WithZero.log (v.valuation K (algebraMap R K f)) = (p:ℤ)*h)
    (a : K) (φ : FactorCover.Ring f m n →ₐ[R] E)
    (hdom : v.valuation K (algebraMap R K f)^(n*n) <
      v.valuation K ((algebraMap R K f)^n-a^p)^(m+n))
    (hobs : p.Coprime (WithZero.log (v.valuation K ((algebraMap R K f)^n-a^p))).natAbs ∨
      ∃ (s : K) (hs : v.valuation K (s^p*((algebraMap R K f)^n-a^p)) = 1),
      ∀ t : v.asIdeal.ResidueField, t^p ≠ boundaryResidue v hs.le)
    (loss : ℚ) (hloss : 0 ≤ loss)
    (hgain : -((WithZero.log (v.valuation K ((algebraMap R K f)^n-a^p)) : ℤ) : ℚ)/p =
      -((n:ℚ)*h)+loss)
    (hroom : ((p-1 : ℕ) : ℚ)*loss ≤ ((L : ℚ)/2-1)*((n : ℚ)*h/L)) :
    WildExpansionBounds K (FactorCover.normalizedBranchOrder A E w) p L
      (φ (FactorCover.B f m n)) (φ (FactorCover.C f m n)) (-((n : ℤ)*h))
      ((n : ℚ)*h/L) (((p-1 : ℕ) : ℚ)*loss) := by
  let b := φ (FactorCover.B f m n)
  let c := φ (FactorCover.C f m n)
  let F := algebraMap R K f
  let y := -(b^L)-algebraMap K E a
  let W := FactorCover.normalizedBranchOrder A E w
  let S := -WithZero.log (v.valuation K (F^n-a^p))
  have hprod : b*c = algebraMap K E F := by
    dsimp [b,c,F]
    rw [← map_mul, FactorCover.mul_coordinates, φ.commutes, IsScalarTower.algebraMap_apply R K E]
  have hrel : b^m+c^n=1 := by
    dsimp [b,c]
    rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]
  have hy : W (-y) = (↑((S:ℚ)/p) : WithTop ℚ) := by
    rw [W.map_neg]
    simpa only [S, Int.cast_neg] using corrected_order_at_branch v w p hm hn hsum hprod hrel hpole hdom
  have hold (t : K) (ht : t ≠ 0) : ∃ j : ℤ, W (algebraMap K E t) = ↑(j:ℚ) :=
    ⟨_, FactorCover.normalizedBranchOrder_restrict v w ht⟩
  have hf0 : F ≠ 0 := (v.valuation K).ne_zero_iff.mp (zero_lt_one.trans hpole).ne'
  refine expansion_bounds_of_wild_pole W f hp.out hL hpL hh hhL hm hn hnm hsum hcop φ hold
    ?_ (-a) (-y) ?_ hy (by simpa only [S, Int.cast_neg] using hgain) hloss hroom ?_
  · rw [IsScalarTower.algebraMap_apply R K E, show W = _ from rfl,
      FactorCover.normalizedBranchOrder_restrict v w hf0, hH]
    push_cast
    rfl
  · dsimp [y,b]
    rw [map_neg]
    ring
  · rcases hobs with ho | ⟨s, hs, hres⟩
    · left
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa only [S, Int.natAbs_neg, Int.natAbs_natCast] using ho
    · right
      have hclose := balanced_corrected_coordinate_close v w p hm hn hsum hprod hrel hpole hdom hs
      obtain ⟨u, c₀, hu, hc₀, hroot⟩ := residue_witness_at_branch v w p hs hres hclose
      refine ⟨-s⁻¹, u, c₀, ?_, hc₀, hroot⟩
      have hs0 : s ≠ 0 := by rintro rfl; simp [hp.out.ne_zero] at hs
      rw [map_neg, map_inv₀, hu]
      change -y = -(algebraMap K E s)⁻¹ * (algebraMap K E s * y)
      rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).mpr hs0), one_mul]

/-- At an actual prime, the entire sharp bound reduces to the old powered
error. Its order or normalized residue distinguishes the two wild cases.
All size and separation hypotheses in this form concern only the old field. -/
theorem greatest_wild_order_at_prime {R : Type*} [CommRing R]
    [Algebra R K] [Algebra R E] [IsScalarTower R K E]
    (p : ℕ) [hp : Fact p.Prime] [CharP E p] (f : R) {m n L h : ℕ}
    (hL : L.Prime) (hpL : p < L) (hh : 0 < h) (hhL : h < L)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hsum : m+n = p*L)
    (hcop : (p*L).Coprime n)
    (haff : ∀ r : R, algebraMap R K r ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap R K r)))
    (hpole : 1 < v.valuation K (algebraMap R K f))
    (hH : WithZero.log (v.valuation K (algebraMap R K f)) = (p:ℤ)*h)
    (a : K) (φ : FactorCover.Ring f m n →ₐ[R] E)
    (hdom : v.valuation K (algebraMap R K f)^(n*n) <
      v.valuation K ((algebraMap R K f)^n-a^p)^(m+n))
    (hobs : p.Coprime (WithZero.log (v.valuation K ((algebraMap R K f)^n-a^p))).natAbs ∨
      ∃ (s : K) (hs : v.valuation K (s^p*((algebraMap R K f)^n-a^p)) = 1),
      ∀ t : v.asIdeal.ResidueField, t^p ≠ boundaryResidue v hs.le)
    (loss : ℚ) (hloss : 0 ≤ loss)
    (hgain : -((WithZero.log (v.valuation K ((algebraMap R K f)^n-a^p)) : ℤ) : ℚ)/p =
      -((n:ℚ)*h)+loss)
    (hroom : ((p-1 : ℕ) : ℚ)*loss ≤ ((L : ℚ)/2-1)*((n : ℚ)*h/L)) :
    IsGreatest (FactorCover.normalizedBranchOrder A E w ''
      (Set.range φ \ Set.range (algebraMap R E))) (↑(-((n : ℚ)*h/L)) : WithTop ℚ) := by
  let W := FactorCover.normalizedBranchOrder A E w
  have hold (t : K) (ht : t ≠ 0) : ∃ j : ℤ, W (algebraMap K E t) = ↑(j:ℚ) :=
    ⟨_, FactorCover.normalizedBranchOrder_restrict v w ht⟩
  have hcoeff (r : R) (hr : algebraMap R E r ≠ 0) : W (algebraMap R E r) ≤ 0 := by
    rw [IsScalarTower.algebraMap_apply R K E] at hr ⊢
    have h0 := ((algebraMap K E).injective.ne_iff' (map_zero _)).mp hr
    rw [show W = _ from rfl, FactorCover.normalizedBranchOrder_restrict v w h0, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    exact_mod_cast neg_nonpos.mpr (haff r h0)
  exact (wild_expansion_bounds_at_prime v w p f hL hpL hh hhL hm hn hnm hsum hcop hpole hH
    a φ hdom hobs loss hloss hgain hroom).greatest_new_order hm hn hsum hp.out.ne_zero hL.one_lt
      φ hcoeff hold

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
