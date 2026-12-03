import HereditaryAtomicity.PrueferBezout
import HereditaryAtomicity.PrueferBranches
import HereditaryAtomicity.SparseProductCut
import Mathlib.RingTheory.Localization.Integer

/-!
# A common coefficient anchor from a Bézout restriction ring

This is the coefficient anchor construction, conditional on the explicit Bézout
restriction-ring conclusion of RES. The branchwise estimate allows the
original selected uniformizer to have negative order at other branches.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {L F : Type*} [Field L] [Field F]

/-- A two-generated fractional ideal over a Bézout subring has a nonzero
principal generator. Both divisibilities and the Bézout linear combination
are retained as literal field equalities. -/
theorem exists_fractional_bezout_pair (C : Subring L) [IsBezout C]
    [IsFractionRing C L] (a b : L) (hb : b ≠ 0) :
    ∃ d : L, d ≠ 0 ∧ ∃ u v s t : C,
      a = d * (u : L) ∧ b = d * (v : L) ∧
      d = (s : L) * a + (t : L) * b := by
  classical
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors C) ({a, b} : Finset L)
  obtain ⟨A, hA⟩ := hc a (by simp)
  obtain ⟨B, hB⟩ := hc b (by simp)
  change (A : L) = (c : C) • a at hA
  change (B : L) = (c : C) • b at hB
  simp only [Algebra.smul_def] at hA hB
  change (A : L) = (c : C).val * a at hA
  change (B : L) = (c : C).val * b at hB
  have hc0 : (c : C).val ≠ 0 := by
    exact Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero c.property)
  let q := IsBezout.gcd A B
  obtain ⟨u, hu⟩ := IsBezout.gcd_dvd_left A B
  obtain ⟨v, hv⟩ := IsBezout.gcd_dvd_right A B
  obtain ⟨s, t, hst⟩ := IsBezout.gcd_eq_sum A B
  have hq0 : (q : L) ≠ 0 := by
    intro hq
    have he : (B : L) = (q : L) * (v : L) := congrArg C.subtype hv
    rw [hq, zero_mul, hB] at he
    exact (mul_ne_zero hc0 hb) he
  let d : L := (q : L) / (c : C).val
  refine ⟨d, div_ne_zero hq0 hc0, u, v, s, t, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hc0
    calc
      (c : C).val * a = (A : L) := hA.symm
      _ = (q : L) * (u : L) := congrArg C.subtype hu
      _ = (c : C).val * (d * (u : L)) := by dsimp [d]; field_simp
  · apply mul_left_cancel₀ hc0
    calc
      (c : C).val * b = (B : L) := hB.symm
      _ = (q : L) * (v : L) := congrArg C.subtype hv
      _ = (c : C).val * (d * (v : L)) := by dsimp [d]; field_simp
  · apply mul_right_cancel₀ hc0
    calc
      d * (c : C).val = (q : L) := div_mul_cancel₀ _ hc0
      _ = (s : L) * (A : L) + (t : L) * (B : L) :=
        (congrArg C.subtype hst).symm
      _ = ((s : L) * a + (t : L) * b) * (c : C).val := by rw [hA, hB]; ring

/-- Extending a literal fractional Bézout identity to a bounded valuation
computes its generator's value exactly. -/
theorem valuation_fractional_bezout (C : Subring L) (g : L →+* F)
    (w : Valuation F ℝ≥0) (hC : ∀ c : C, w (g c) ≤ 1)
    {a b d : L} (u v s t : C)
    (ha : a = d * (u : L)) (hb : b = d * (v : L))
    (hd : d = (s : L) * a + (t : L) * b) :
    w (g d) = max (w (g a)) (w (g b)) := by
  apply le_antisymm
  · rw [hd, map_add, map_mul, map_mul]
    exact (w.map_add _ _).trans (max_le_max
      (by simpa using mul_le_mul_of_nonneg_right (hC s) (zero_le : 0 ≤ w (g a)))
      (by simpa using mul_le_mul_of_nonneg_right (hC t) (zero_le : 0 ≤ w (g b))))
  · apply max_le
    · rw [ha, map_mul, map_mul]
      simpa using mul_le_mul_of_nonneg_left (hC u) (zero_le : 0 ≤ w (g d))
    · rw [hb, map_mul, map_mul]
      simpa using mul_le_mul_of_nonneg_left (hC v) (zero_le : 0 ≤ w (g d))

/-- The corrected IC estimate: no sign condition is imposed on α. -/
theorem coefficient_anchor_order_bound (m : ℕ) (hm : 0 < m) (α β : ℝ) :
    β / m ≤ α + β - min ((m : ℝ) * α) β := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases h : β ≤ (m : ℝ) * α
  · rw [min_eq_right h]
    exact (div_le_iff₀ hm0).mpr (by nlinarith)
  · have h' : (m : ℝ) * α ≤ β := le_of_not_ge h
    rw [min_eq_left h']
    apply (div_le_iff₀ hm0).mpr
    have hmul := mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr h')
    nlinarith

/-- The additive-order form of the fractional Bézout calculation. -/
theorem order_fractional_bezout (C : Subring L) (g : L →+* F)
    (w : Valuation F ℝ≥0) (hC : ∀ c : C, w (g c) ≤ 1)
    {a b d : L} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (u v s t : C)
    (ha : a = d * (u : L)) (hb : b = d * (v : L))
    (hd : d = (s : L) * a + (t : L) * b) :
    realValuationOrder w (g d) =
      min (realValuationOrder w (g a)) (realValuationOrder w (g b)) := by
  have he := valuation_fractional_bezout C g w hC u v s t ha hb hd
  have ha' : g a ≠ 0 := (map_ne_zero_iff g g.injective).mpr ha0
  have hb' : g b ≠ 0 := (map_ne_zero_iff g g.injective).mpr hb0
  rcases le_total (realValuationOrder w (g a)) (realValuationOrder w (g b)) with h | h
  · have hv := (realValuationOrder_le_iff w ha' hb').mp h
    rw [max_eq_left hv] at he
    rw [min_eq_left h]
    simp only [realValuationOrder, he]
  · have hv := (realValuationOrder_le_iff w hb' ha').mp h
    rw [max_eq_right hv] at he
    rw [min_eq_right h]
    simp only [realValuationOrder, he]

/-- IC's simultaneous coefficient-field construction. The original r can
have poles at other branches. Its replacement π stays in the same field L. -/
theorem exists_coefficient_anchor_of_bezout
    (C : Subring L) [IsBezout C] [IsFractionRing C L]
    (g : L →+* F) {ι : Type*} (w : ι → Valuation F ℝ≥0)
    (hC : ∀ i (c : C), w i (g c) ≤ 1)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (m : ℕ) (hm : 0 < m)
    (i₀ : ι) (hr : realValuationOrder (w i₀) (g r) = 1)
    (hx : realValuationOrder (w i₀) (g x) = m)
    (hxpos : ∀ i, 0 < realValuationOrder (w i) (g x)) :
    ∃ π : L, π ≠ 0 ∧ realValuationOrder (w i₀) (g π) = 1 ∧
      (∀ i, realValuationOrder (w i) (g x) / m ≤ realValuationOrder (w i) (g π)) ∧
      (∀ i, 0 < realValuationOrder (w i) (g π)) ∧
      (∀ i, w i (g (π ^ m / x)) ≤ 1) := by
  obtain ⟨d, hd0, u, v, s, t, ha, hb, hd⟩ :=
    exists_fractional_bezout_pair C (r ^ m) x hx0
  let π := r * x / d
  have hπ0 : π ≠ 0 := div_ne_zero (mul_ne_zero hr0 hx0) hd0
  have hr' : g r ≠ 0 := (map_ne_zero_iff g g.injective).mpr hr0
  have hx' : g x ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx0
  have hd' : g d ≠ 0 := (map_ne_zero_iff g g.injective).mpr hd0
  have hπ' : g π ≠ 0 := (map_ne_zero_iff g g.injective).mpr hπ0
  have hord (i : ι) : realValuationOrder (w i) (g π) =
      realValuationOrder (w i) (g r) + realValuationOrder (w i) (g x) -
        min ((m : ℝ) * realValuationOrder (w i) (g r))
          (realValuationOrder (w i) (g x)) := by
    have hdi := order_fractional_bezout C g (w i) (hC i) (pow_ne_zero m hr0) hx0
      u v s t ha hb hd
    rw [map_pow, realValuationOrder_pow] at hdi
    dsimp only [π]
    rw [map_div₀, map_mul, realValuationOrder_div (w i) (mul_ne_zero hr' hx') hd',
      realValuationOrder_mul (w i) hr' hx', hdi]
  have hbound (i : ι) : realValuationOrder (w i) (g x) / m ≤
      realValuationOrder (w i) (g π) := by
    rw [hord]
    exact coefficient_anchor_order_bound m hm _ _
  have hpos (i : ι) : 0 < realValuationOrder (w i) (g π) :=
    (div_pos (hxpos i) (Nat.cast_pos.mpr hm)).trans_le (hbound i)
  refine ⟨π, hπ0, ?_, hbound, hpos, ?_⟩
  · rw [hord, hr, hx]
    simp
  · intro i
    apply (realValuationOrder_nonneg_iff (w i)
      ((map_ne_zero_iff g g.injective).mpr (div_ne_zero (pow_ne_zero m hπ0) hx0))).mp
    rw [map_div₀, map_pow, realValuationOrder_div (w i) (pow_ne_zero m hπ') hx',
      realValuationOrder_pow]
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp (hbound i)
    nlinarith

/-- The literal ambient intersection of the supplied valuation rings. -/
def anchorValuationIntersection {ι : Type*} (w : ι → Valuation F ℝ≥0) : Subring F :=
  ⨅ i, (w i).valuationSubring.toSubring

@[simp] theorem mem_anchorValuationIntersection {ι : Type*}
    (w : ι → Valuation F ℝ≥0) (a : F) :
    a ∈ anchorValuationIntersection w ↔ ∀ i, w i a ≤ 1 := by
  simp [anchorValuationIntersection, Valuation.mem_valuationSubring_iff]

/-- Strictly positive values at every member of an arbitrary family put an
intersection element in the actual Jacobson radical, without assuming its
maximal ideals have already been identified with the family. -/
theorem mem_jacobson_anchorValuationIntersection_of_positive {ι : Type*} [Nonempty ι]
    (w : ι → Valuation F ℝ≥0) (a : anchorValuationIntersection w)
    (ha : ∀ i, w i (a : F) < 1) :
    a ∈ Ideal.jacobson (⊥ : Ideal (anchorValuationIntersection w)) := by
  apply Ideal.mem_jacobson_bot.mpr
  intro b
  let z : F := (a : F) * (b : F) + 1
  have hz (i : ι) : w i z = 1 := by
    change w i ((a : F) * (b : F) + 1) = 1
    rw [← (w i).map_one]
    apply (w i).map_add_eq_of_lt_right
    rw [map_one, map_mul]
    exact (mul_le_of_le_one_right (zero_le : 0 ≤ w i (a : F))
      ((mem_anchorValuationIntersection w (b : F)).mp b.property i)).trans_lt (ha i)
  have hzInv : z⁻¹ ∈ anchorValuationIntersection w := by
    apply (mem_anchorValuationIntersection w _).mpr
    intro i
    rw [map_inv₀, hz, inv_one]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨z⁻¹, hzInv⟩, ?_⟩
  apply Subtype.ext
  change z * z⁻¹ = 1
  apply mul_inv_cancel₀
  intro hz0
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := hz i
  rw [hz0, map_zero] at h
  exact zero_ne_one h

/-- Actual IC in an ambient valuation intersection, using its literal
restriction ring in L. The replacement belongs to the Jacobson radical of B,
and its m-th power divided by x belongs to B. -/
theorem exists_coefficient_anchor_in_intersection
    (B : Subring F) (g : L →+* F) [IsBezout (B.comap g)]
    [IsFractionRing (B.comap g) L]
    {ι : Type*} (w : ι → Valuation F ℝ≥0)
    (hB : B = anchorValuationIntersection w)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (m : ℕ) (hm : 0 < m)
    (i₀ : ι) (hr : realValuationOrder (w i₀) (g r) = 1)
    (hx : realValuationOrder (w i₀) (g x) = m)
    (hxpos : ∀ i, 0 < realValuationOrder (w i) (g x)) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder (w i₀) (g π) = 1 ∧ g (π ^ m / x) ∈ B ∧
      ∀ i, realValuationOrder (w i) (g x) / m ≤ realValuationOrder (w i) (g π) := by
  have hC (i : ι) (c : B.comap g) : w i (g c) ≤ 1 := by
    apply (mem_anchorValuationIntersection w _).mp
      (show g (c : L) ∈ anchorValuationIntersection w from hB ▸ c.property)
  obtain ⟨π, hπ0, hπnorm, hbound, hpos, hquot⟩ :=
    exists_coefficient_anchor_of_bezout (B.comap g) g w hC r x hr0 hx0 m hm i₀ hr hx hxpos
  have hπval (i : ι) : w i (g π) < 1 :=
    (realValuationOrder_pos_iff (w i) ((map_ne_zero_iff g g.injective).mpr hπ0)).mp (hpos i)
  have hπB : g π ∈ B := by
    rw [hB]
    exact (mem_anchorValuationIntersection w _).mpr (fun i => (hπval i).le)
  refine ⟨π, hπB, hπ0, ?_, hπnorm, ?_, hbound⟩
  · subst B
    let : Nonempty ι := ⟨i₀⟩
    exact mem_jacobson_anchorValuationIntersection_of_positive w ⟨g π, hπB⟩ hπval
  · rw [hB]
    exact (mem_anchorValuationIntersection w _).mpr hquot

/-- IC with an actual Jacobson input. The supplied maximal ideals are exactly
the centers of the valuation family on B; this is the branch interface used
for a one-dimensional Prüfer domain. No IC conclusion is a premise. -/
theorem exists_coefficient_anchor_of_jacobson
    (B : Subring F) (g : L →+* F) [IsBezout (B.comap g)]
    [IsFractionRing (B.comap g) L]
    {ι : Type*} (w : ι → Valuation F ℝ≥0)
    (hB : B = anchorValuationIntersection w)
    (M : ι → Ideal B) (hM : ∀ i, (M i).IsMaximal)
    (hcenter : ∀ i (b : B), b ∈ M i ↔ w i (b : F) < 1)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (m : ℕ) (hm : 0 < m) (i₀ : ι)
    (hr : realValuationOrder (w i₀) (g r) = 1)
    (hx : realValuationOrder (w i₀) (g x) = m) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder (w i₀) (g π) = 1 ∧ g (π ^ m / x) ∈ B ∧
      ∀ i, realValuationOrder (w i) (g x) / m ≤ realValuationOrder (w i) (g π) := by
  apply exists_coefficient_anchor_in_intersection B g w hB r x hr0 hx0 m hm i₀ hr hx
  intro i
  apply (realValuationOrder_pos_iff (w i) ((map_ne_zero_iff g g.injective).mpr hx0)).mpr
  exact (hcenter i ⟨g x, hxB⟩).mp
    ((show Ideal.jacobson (⊥ : Ideal B) ≤ M i from sInf_le ⟨bot_le, hM i⟩) hxJ)

/-- IC at the actual maximal branches of a Prüfer domain. All intersection
and maximal-center identities are proved from the source localizations. -/
theorem exists_coefficient_anchor_at_pruefer_branches
    (B : Subring F) [IsFractionRing B F] (hB : IsPrueferDomain B)
    (g : L →+* F) [IsBezout (B.comap g)] [IsFractionRing (B.comap g) L]
    (w : MaximalSpectrum B → Valuation F ℝ≥0)
    (hw : ∀ P, (w P).valuationSubring = prueferMaximalValuation B hB P)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (m : ℕ) (hm : 0 < m) (P₀ : MaximalSpectrum B)
    (hr : realValuationOrder (w P₀) (g r) = 1)
    (hx : realValuationOrder (w P₀) (g x) = m) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder (w P₀) (g π) = 1 ∧ g (π ^ m / x) ∈ B ∧
      ∀ P, realValuationOrder (w P) (g x) / m ≤ realValuationOrder (w P) (g π) := by
  have hInt : B = anchorValuationIntersection w := by
    ext a
    rw [mem_pruefer_iff_mem_all_maximalValuations B hB,
      mem_anchorValuationIntersection]
    apply forall_congr'
    intro P
    rw [← hw P]
    rfl
  have hcenter (P : MaximalSpectrum B) (b : B) : b ∈ P.asIdeal ↔ w P (b : F) < 1 := by
    have hequiv : (w P).IsEquiv (prueferMaximalValuation B hB P).valuation := by
      rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
      exact hw P
    have h := hequiv.lt_iff_lt (x := (b : F)) (y := (1 : F))
    simpa only [map_one] using
      (prueferMaximalValuation_lt_one_iff B hB P b).symm.trans h.symm
  exact exists_coefficient_anchor_of_jacobson B g w hInt
    (fun P => P.asIdeal) (fun P => P.isMaximal) hcenter
    r x hr0 hx0 hxB hxJ m hm P₀ hr hx

/-- The coefficient anchor assuming only the explicit restriction-ring output of RES.
All unchosen branch valuations are constructed from actual maximal stalks;
the supplied normalized valuation is retained at the chosen branch. -/
theorem exists_coefficient_anchor_pruefer
    (B : Subring F) [IsFractionRing B F] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (g : L →+* F) [IsBezout (B.comap g)] [IsFractionRing (B.comap g) L]
    (P₀ : MaximalSpectrum B) (v : Valuation F ℝ≥0)
    (hv : v.valuationSubring = prueferMaximalValuation B hB P₀)
    (r x : L) (hr0 : r ≠ 0) (hx0 : x ≠ 0) (hxB : g x ∈ B)
    (hxJ : (⟨g x, hxB⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B))
    (m : ℕ) (hm : 0 < m)
    (hr : realValuationOrder v (g r) = 1)
    (hx : realValuationOrder v (g x) = m) :
    ∃ π : L, ∃ hπ : g π ∈ B, π ≠ 0 ∧
      (⟨g π, hπ⟩ : B) ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      realValuationOrder v (g π) = 1 ∧ g (π ^ m / x) ∈ B := by
  classical
  let w : MaximalSpectrum B → Valuation F ℝ≥0 := fun P =>
    if P = P₀ then v else prueferMaximalRealValuation B hB hfield P
  have hw (P : MaximalSpectrum B) : (w P).valuationSubring =
      prueferMaximalValuation B hB P := by
    dsimp only [w]
    split_ifs with h
    · subst P; exact hv
    · exact prueferMaximalRealValuation_valuationSubring B hB hfield P
  have hw₀ : w P₀ = v := by simp [w]
  obtain ⟨π, hπ, hπ0, hπJ, hπv, hquot, _⟩ :=
    exists_coefficient_anchor_at_pruefer_branches B hB g w hw
      r x hr0 hx0 hxB hxJ m hm P₀ (hw₀.symm ▸ hr) (hw₀.symm ▸ hx)
  exact ⟨π, hπ, hπ0, hπJ, hw₀ ▸ hπv, hquot⟩

end HereditaryAtomicity.DVRBase
