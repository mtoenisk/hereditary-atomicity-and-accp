import Mathlib.RingTheory.Valuation.ValuationSubring
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidue

/-!
# Independent residues and cancellation in a corrected block

An integral family whose residues are linearly independent over the old
residue field has no cancellation among its terms with old coefficients.
Dividing all coefficients by one of maximal value reduces the assertion to
linear independence in the residue field. Rescaling each member by an old
field element preserves the estimate.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsLocalRing
variable {K E Γ : Type*} [Field K] [Field E] [Algebra K E]
    [LinearOrderedCommGroupWithZero Γ]

/-- The residue field map for the restriction of a valuation to the old field. -/
noncomputable def restrictedResidueMap (K : Type*) [Field K] [Algebra K E] (v : Valuation E Γ) :
    ResidueField (v.comap (algebraMap K E)).valuationSubring →+* ResidueField v.valuationSubring := by
  let v₀ := v.comap (algebraMap K E)
  let f := ((algebraMap K E).comp v₀.valuationSubring.toSubring.subtype).codRestrict
    v.valuationSubring (fun a => a.property)
  let : IsLocalHom f := ⟨fun a h =>
    (Valuation.valuationSubring.integers v₀).isUnit_iff_valuation_eq_one.mpr
      ((Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp h)⟩
  exact ResidueField.map f

/-- The image of the old residue field in the residue field upstairs. -/
noncomputable def oldResidues (K : Type*) [Field K] [Algebra K E] (v : Valuation E Γ) :
    Subfield (ResidueField v.valuationSubring) :=
  (restrictedResidueMap K v).fieldRange

/-- Every old residue has an integral old field representative. -/
theorem mem_oldResidues_iff (v : Valuation E Γ) (x : ResidueField v.valuationSubring) :
    x ∈ oldResidues K v ↔ ∃ (a : K) (ha : v (algebraMap K E a) ≤ 1),
      residue v.valuationSubring ⟨algebraMap K E a, ha⟩ = x := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective q
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨residue _ (⟨a, ha⟩ : (v.comap (algebraMap K E)).valuationSubring), rfl⟩

/-- Dividing by a coefficient of maximal value makes its residue equal to one.
The normalized sum is then a unit by independence of the residues. -/
theorem term_le_sum_of_independent_residues (v : Valuation E Γ)
    {ι : Type*} [Fintype ι] (t : ι → v.valuationSubring)
    (hlin : LinearIndependent (oldResidues K v) (fun i => residue _ (t i)))
    (a : ι → K) (i : ι) :
    v (algebraMap K E (a i) * (t i : E)) ≤
      v (∑ j, algebraMap K E (a j) * (t j : E)) := by
  classical
  let ιK := algebraMap K E
  by_cases hai : a i = 0
  · simp [hai]
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => v (ιK (a k))) (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  have hia : v (ιK (a i)) ≠ 0 := by simpa [ιK] using hai
  have hjpos : 0 < v (ιK (a j)) := (pos_iff_ne_zero.mpr hia).trans_le (hj i (Finset.mem_univ i))
  have hj0 : a j ≠ 0 := by
    rintro hz
    simp [hz] at hjpos
  have hd (k) : v (ιK (a k / a j)) ≤ 1 := by
    rw [map_div₀, map_div₀, div_le_one₀ hjpos]
    exact hj k (Finset.mem_univ k)
  let d (k) : v.valuationSubring := ⟨ιK (a k / a j), hd k⟩
  let r (k) : oldResidues K v := ⟨residue _ (d k),
    (mem_oldResidues_iff v _).2 ⟨a k / a j, hd k, rfl⟩⟩
  let s : v.valuationSubring := ∑ k, d k * t k
  have hunit : IsUnit s := by
    apply (residue_ne_zero_iff_isUnit s).mp
    intro hzero
    have rel : ∑ k, r k • residue _ (t k) = 0 := by
      simpa only [s, map_sum, map_mul, Subfield.smul_def, smul_eq_mul, r] using hzero
    have hjz := congrArg Subtype.val (Fintype.linearIndependent_iff.mp hlin r rel j)
    have hdj : d j = 1 := Subtype.ext (by simp [d, hj0])
    change residue _ (d j) = 0 at hjz
    simp [hdj] at hjz
  have hvu : v (s : E) = 1 := (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp hunit
  have scale : ιK (a j) * (s : E) = ∑ k, ιK (a k) * (t k : E) := by
    change ιK (a j) * v.valuationSubring.toSubring.subtype (∑ k, d k * t k) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ιK (a j) * (ιK (a k / a j) * (t k : E)) = _
    rw [← mul_assoc, ← map_mul]
    simp [hj0, mul_comm (a j)]
  change v (ιK (a i) * (t i : E)) ≤ _
  rw [← scale, map_mul, map_mul, hvu, mul_one]
  exact (mul_le_of_le_one_right (zero_le : 0 ≤ v (ιK (a i))) (t i).property).trans (hj i (Finset.mem_univ i))

/-- The additive order of a polynomial of degree less than p is bounded above
by each term's order when an old rescaling of its argument has independent
residue powers through degree p−1. -/
theorem corrected_order_le_term_of_independent_residues (w : AddValuation E (WithTop ℚ))
    (p : ℕ) (u : (AddValuation.toValuation w).valuationSubring)
    (hlin : LinearIndependent (oldResidues K (AddValuation.toValuation w))
      (fun i : Fin p => residue _ u ^ (i : ℕ)))
    (z : K) (a : Fin p → K) (i : Fin p) :
    w (∑ j, algebraMap K E (a j) * (algebraMap K E z * (u : E)) ^ (j : ℕ)) ≤
      w (algebraMap K E (a i) * (algebraMap K E z * (u : E)) ^ (i : ℕ)) := by
  have h := term_le_sum_of_independent_residues (AddValuation.toValuation w)
    (fun j : Fin p => u ^ (j : ℕ)) (by simpa only [map_pow] using hlin)
    (fun j => a j * z ^ (j : ℕ)) i
  change w (∑ j : Fin p, algebraMap K E (a j * z ^ (j : ℕ)) * ((u ^ (j : ℕ) : _) : E)) ≤
    w (algebraMap K E (a i * z ^ (i : ℕ)) * ((u ^ (i : ℕ) : _) : E)) at h
  have coepow (n : ℕ) : ((u ^ n : (AddValuation.toValuation w).valuationSubring) : E) = (u : E) ^ n :=
    map_pow (AddValuation.toValuation w).valuationSubring.toSubring.subtype u n
  simpa only [map_mul, map_pow, mul_pow, coepow, mul_assoc] using h

/-- A normalized residue with a pth power in the old residue field outside
its pth powers supplies all p independent initial powers. -/
theorem corrected_order_le_term_of_nonpower_residue (w : AddValuation E (WithTop ℚ))
    {p : ℕ} (hp : p.Prime) (u : (AddValuation.toValuation w).valuationSubring)
    (c : oldResidues K (AddValuation.toValuation w)) (hc : ∀ b : oldResidues K _, b ^ p ≠ c)
    (hup : residue _ u ^ p = (c : ResidueField _)) (z : K) (a : Fin p → K) (i : Fin p) :
    w (∑ j, algebraMap K E (a j) * (algebraMap K E z * (u : E)) ^ (j : ℕ)) ≤
      w (algebraMap K E (a i) * (algebraMap K E z * (u : E)) ^ (i : ℕ)) := by
  apply corrected_order_le_term_of_independent_residues w p u _ z a i
  let F := oldResidues K (AddValuation.toValuation w)
  have hmin := (minpoly_and_dvd_finrank_of_prime_root hp (k := F) hc hup).1
  have hd : (minpoly F (residue _ u)).natDegree = p := by
    rw [hmin, Polynomial.natDegree_X_pow_sub_C]
  let P (n : ℕ) := LinearIndependent F (fun i : Fin n => residue _ u ^ (i : ℕ))
  exact (congrArg P hd).mp (linearIndependent_pow (K := F) (residue _ u))

/-- Testing equality of integral residues amounts to checking positive order
of their difference. -/
private theorem residue_eq_iff_close (v : Valuation E Γ) (u t : v.valuationSubring) :
    residue _ u = residue _ t ↔ v ((u : E) - (t : E)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

/-- An old unit has no pth root in the old residue field precisely when no
integral old element approximates such a root to positive order. If a
normalized new coordinate does, its first p powers do not cancel. -/
theorem corrected_order_le_term_of_residue_test (w : AddValuation E (WithTop ℚ))
    {p : ℕ} (hp : p.Prime) (u : (AddValuation.toValuation w).valuationSubring)
    (c : K) (hc : 0 ≤ w (algebraMap K E c))
    (hno : ∀ b : K, 0 ≤ w (algebraMap K E b) → w (algebraMap K E (b ^ p - c)) ≤ 0)
    (hclose : 0 < w ((u : E) ^ p - algebraMap K E c))
    (z : K) (a : Fin p → K) (i : Fin p) :
    w (∑ j, algebraMap K E (a j) * (algebraMap K E z * (u : E)) ^ (j : ℕ)) ≤
      w (algebraMap K E (a i) * (algebraMap K E z * (u : E)) ^ (i : ℕ)) := by
  let v := AddValuation.toValuation w
  let c₀ : v.valuationSubring := ⟨algebraMap K E c, hc⟩
  let r : oldResidues K v := ⟨residue _ c₀, (mem_oldResidues_iff v _).2 ⟨c, hc, rfl⟩⟩
  apply corrected_order_le_term_of_nonpower_residue w hp u r _ _ z a i
  · intro b hb
    obtain ⟨b₀, hb₀, hbr⟩ := (mem_oldResidues_iff v _).mp b.property
    let t : v.valuationSubring := ⟨algebraMap K E b₀, hb₀⟩
    have hres : residue _ (t ^ p) = residue _ c₀ := by
      rw [map_pow, show residue _ t = (b : ResidueField _) from hbr]
      exact congrArg Subtype.val hb
    have hr := (residue_eq_iff_close v _ _).mp hres
    change 0 < w (algebraMap K E b₀ ^ p - algebraMap K E c) at hr
    rw [← map_pow, ← map_sub] at hr
    exact (hno b₀ hb₀).not_gt hr
  · change residue _ u ^ p = residue _ c₀
    rw [← map_pow]
    exact (residue_eq_iff_close v _ _).mpr hclose

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
