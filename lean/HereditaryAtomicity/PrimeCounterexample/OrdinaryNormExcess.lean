import HereditaryAtomicity.PrimeCounterexample.OrdinaryResidueFactors
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification
import HereditaryAtomicity.PrimeCounterexample.OrdinaryLocalDescent

/-!
# Local norm excess on a protected ordinary fibre

Clearing a common uniformizer from the coefficients leaves a polynomial
with nonzero residue. Its positive contributions on the nonzero-ratio chart
have total residue degree at most its degree. On the ratio-zero chart
they occur only if the constant coefficient exceeds the local content.
-/

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess

open Polynomial IsDedekindDomain CharTwoCounterexample
open SmallDivisorDescent OrdinaryResidueFactors OrdinaryFibreRamification
open scoped Polynomial WithZero BigOperators

noncomputable section

private theorem ord_nonneg {B : Type*} [CommRing B] [IsDedekindDomain B]
    (Q : HeightOneSpectrum B) {z : B} (hz : z ≠ 0) : 0 ≤ ord Q z := by
  have h := (WithZero.log_le_log (Q.intValuation_ne_zero _ hz) one_ne_zero).mpr
    (Q.intValuation_le_one z)
  simpa [ord] using h

private theorem ord_eq_zero_iff {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : HeightOneSpectrum B) {z : B} (hz : z ≠ 0) : ord P z = 0 ↔ z ∉ P.asIdeal := by
  rw [ord, neg_eq_zero, ← HeightOneSpectrum.intValuation_eq_one_iff]
  exact ⟨fun h => by simpa [h] using (WithZero.exp_log (P.intValuation_ne_zero _ hz)).symm,
    fun h => by simp [h]⟩

private theorem ord_cleared {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : HeightOneSpectrum B) {s b x u : B} (hs : s ∉ P.asIdeal) (hb : b ≠ 0)
    (hx : x ≠ 0) (h : s*x = b*u) : ord P x = ord P b + ord P u := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ P.asIdeal.zero_mem)
  have hu : u ≠ 0 := fun hu => (mul_ne_zero hs0 hx) (h.trans (by simp [hu]))
  have hmul (a b : B) (ha : a ≠ 0) (hb : b ≠ 0) : ord P (a*b) = ord P a + ord P b := by
    simp only [ord, map_mul, WithZero.log_mul (P.intValuation_ne_zero _ ha) (P.intValuation_ne_zero _ hb)]
    ring
  have heq := congrArg (ord P) h
  rwa [hmul s x hs0 hx, hmul b u hb hu, (ord_eq_zero_iff P hs0).mpr hs, zero_add] at heq

private theorem weighted_excess_le {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (excess : ι → ℤ) {limit : ℤ} (hlim : 0 ≤ limit)
    {J : ℕ} (hd : ∑ i ∈ s, deg i ≤ J) (he : ∀ i ∈ s, excess i ≤ limit) :
    ∑ i ∈ s, (deg i : ℤ)*excess i ≤ J*limit := by
  calc
    _ ≤ ∑ i ∈ s, (deg i : ℤ)*limit := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (he i hi) (Int.natCast_nonneg _)
    _ = ((∑ i ∈ s, deg i : ℕ) : ℤ)*limit := by push_cast; rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hlim

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

local instance (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField := residueExtension P Q

/-- Content clearing with separate degree budgets for nonzero- and zero-ratio
sheets. The former budget can be zero if every nonzero residue of the ratio
has degree exceeding that of the reduced polynomial. -/
theorem fibre_excess_bounds_of_residue_tests (P : HeightOneSpectrum A)
    (y : B) {m N : ℕ} [Module.Free A B]
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    {f : A} (hf : f ≠ 0) (p : A[X]) (hc : p.coeff 0 ≠ 0)
    (hdiv : aeval y p ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R)
    (hNZ : ∀ s : Finset (P.asIdeal.primesOver B),
      (∀ Q ∈ s, algebraMap B Q.val.ResidueField y ≠ 0) →
      ∀ u : P.asIdeal.ResidueField[X], u ≠ 0 → u.natDegree ≤ p.natDegree →
      (∀ Q ∈ s, aeval (algebraMap B Q.val.ResidueField y) u = 0) →
      ∑ Q ∈ s, Q.val.inertiaDeg A ≤ N)
    (hZ : ∀ s : Finset (P.asIdeal.primesOver B),
      (∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) → ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, p.coeff j ≠ 0 → ord P b ≤ ord P (p.coeff j)) ∧
      0 ≤ fibreOrder P (aeval y p) - Module.finrank A B * ord P b ∧
      fibreOrder P (aeval y p) - Module.finrank A B * ord P b ≤
        N * ord P f + m * (R : ℤ) * (ord P (p.coeff 0) - ord P b) := by
  classical
  let ι := algebraMap A B
  let ρ := algebraMap A P.asIdeal.ResidueField
  have hι := FaithfulSMul.algebraMap_injective A B
  have hfB : ι f ≠ 0 := (map_ne_zero_iff ι hι).mpr hf
  have hp : p ≠ 0 := fun h => hc (by simp [h])
  have hpB : aeval y p ≠ 0 := ne_zero_of_dvd_ne_zero hfB hdiv
  obtain ⟨b,s,u,hb,hs,hclear,hu⟩ := exists_cleared_content P p hp
  have hs0 : s ≠ 0 := fun h => hs (h ▸ P.asIdeal.zero_mem)
  have heval : ι s * aeval y p = ι b * aeval y u := by
    simpa only [map_mul, aeval_C] using congrArg (aeval y) hclear
  have huB : aeval y u ≠ 0 := fun h => (mul_ne_zero ((map_ne_zero_iff ι hι).mpr hs0) hpB)
    (heval.trans (by simp [h]))
  have hcoeff (j : ℕ) : s*p.coeff j = b*u.coeff j := by
    simpa only [coeff_C_mul] using congrArg (fun h => coeff h j) hclear
  have huj (j : ℕ) (hj : p.coeff j ≠ 0) : u.coeff j ≠ 0 := fun h =>
    (mul_ne_zero hs0 hj) ((hcoeff j).trans (by simp [h]))
  have hcj (j : ℕ) (hj : p.coeff j ≠ 0) := ord_cleared P hs hb hj (hcoeff j)
  have hmin (j : ℕ) (hj : p.coeff j ≠ 0) : ord P b ≤ ord P (p.coeff j) := by
    rw [hcj j hj]; exact le_add_of_nonneg_right (ord_nonneg P (huj j hj))
  refine ⟨b, hb, hmin, ?_⟩
  let d (Q : P.asIdeal.primesOver B) := Q.val.inertiaDeg A
  let v (Q : P.asIdeal.primesOver B) := ord (above P Q) (aeval y u)
  let r (Q : P.asIdeal.primesOver B) := algebraMap B Q.val.ResidueField y
  let ū := u.map ρ
  let test (Q : P.asIdeal.primesOver B) := aeval (r Q) ū
  have hval (Q : P.asIdeal.primesOver B) : ord (above P Q) (aeval y p) = ord P b + v Q := by
    have hsQ : ι s ∉ (above P Q).asIdeal := mt (Q.val.mem_of_liesOver P.asIdeal s).mpr hs
    rw [ord_cleared (above P Q) hsQ ((map_ne_zero_iff ι hι).mpr hb) hpB heval,
      ord_eq_of_radical_map P Q hrad]
  have hv (Q : P.asIdeal.primesOver B) : v Q ≤ ord P f := by
    have h := order_le_of_dvd (above P Q) hfB hdiv
    change ord (above P Q) (aeval y p) ≤ ord (above P Q) (ι f) at h
    rw [hval, ord_eq_of_radical_map P Q hrad] at h
    linarith only [h, ord_nonneg P hb]
  have hvzero (Q : P.asIdeal.primesOver B) (h : test Q ≠ 0) : v Q = 0 := by
    have hunit := intValuation_normalized_eval_eq_one (above P Q) ι ρ
      (by ext a; exact (Ideal.ResidueField.map_algebraMap P.asIdeal Q.val ι (Q.val.over_def P.asIdeal) a).symm)
      u y h
    change -WithZero.log ((above P Q).intValuation (u.eval₂ ι y)) = 0
    simp [hunit]
  let nz := Finset.univ.filter fun Q => r Q ≠ 0 ∧ test Q = 0
  let z := Finset.univ.filter fun Q => r Q = 0
  have hdnz : ∑ Q ∈ nz, d Q ≤ N := by
    have hdeg : u.natDegree = p.natDegree := by
      simpa only [natDegree_C_mul hs0, natDegree_C_mul hb] using (congrArg natDegree hclear).symm
    exact hNZ nz (fun Q hQ => (Finset.mem_filter.mp hQ).2.1) ū hu
      (natDegree_map_le.trans_eq hdeg) (fun Q hQ => (Finset.mem_filter.mp hQ).2.2)
  have hdz := hZ z (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  have hnz := weighted_excess_le nz d v (ord_nonneg P hf) hdnz (fun Q _ => hv Q)
  have hz : ∑ Q ∈ z, (d Q : ℤ)*v Q ≤ m*(R : ℤ)*(ord P (p.coeff 0)-ord P b) := by
    by_cases h0 : ord P (p.coeff 0) = ord P b
    · have hu0 : ū.coeff 0 ≠ 0 := by
        have hunit : ord P (u.coeff 0) = 0 := by linarith only [hcj 0 hc, h0]
        simpa only [ū, ρ, coeff_map, ne_eq, Ideal.algebraMap_residueField_eq_zero]
          using (ord_eq_zero_iff P (huj 0 hc)).mp hunit
      have hvan (Q) (hQ : Q ∈ z) : v Q = 0 := by
        apply hvzero
        have hr : r Q = 0 := (Finset.mem_filter.mp hQ).2
        simpa [test, hr, ← coeff_zero_eq_aeval_zero'] using
          ((_root_.map_ne_zero (algebraMap P.asIdeal.ResidueField Q.val.ResidueField)).mpr hu0)
      rw [Finset.sum_eq_zero (fun Q hQ => by rw [hvan Q hQ, mul_zero]), h0, sub_self, mul_zero]
    · have hpos : 1 ≤ ord P (p.coeff 0) - ord P b := by have := hmin 0 hc; omega
      exact (weighted_excess_le z d v (Int.natCast_nonneg R) hdz (fun Q _ => (hv Q).trans hR)).trans
        (le_mul_of_one_le_right (by positivity) hpos)
  have htotal := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal B
  have hsum : ∑ Q, d Q = Module.finrank A B := by
    simpa only [ramification_one_of_radical_map P _ hrad, one_mul, d] using htotal
  have hexcess : fibreOrder P (aeval y p) - Module.finrank A B * ord P b = ∑ Q, (d Q : ℤ)*v Q := by
    simp only [fibreOrder, hval, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Nat.cast_sum, show ∑ Q : P.asIdeal.primesOver B, Q.val.inertiaDeg A = _ from hsum]
    ring
  rw [hexcess]
  constructor
  · exact Finset.sum_nonneg (fun Q _ => mul_nonneg (Int.natCast_nonneg _) (ord_nonneg (above P Q) huB))
  apply le_trans _ (add_le_add hnz hz)
  apply le_of_eq
  rw [← Fintype.sum_ite_mem nz, ← Fintype.sum_ite_mem z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h0 : r Q = 0
  · simp [nz, z, h0]
  · by_cases hroot : test Q = 0
    · simp [nz, z, h0, hroot]
    · simp [nz, z, h0, hroot, hvzero Q hroot]

/-- Local norm bound for the ordinary presentation, allowing any splitting
of the protected fibre. The content is the order of an actual old element.
The sole ramification input is reducedness of the extended prime. -/
theorem fibre_excess_bounds (P : HeightOneSpectrum A)
    (x y : B) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [Module.Free A B] (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    {f : A} (hf : f ≠ 0) (p : A[X]) (hc : p.coeff 0 ≠ 0)
    (hdiv : aeval y p ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, p.coeff j ≠ 0 → ord P b ≤ ord P (p.coeff j)) ∧
      0 ≤ fibreOrder P (aeval y p) - Module.finrank A B * ord P b ∧
      fibreOrder P (aeval y p) - Module.finrank A B * ord P b ≤
        p.natDegree * ord P f + m * (R : ℤ) * (ord P (p.coeff 0) - ord P b) := by
  apply fibre_excess_bounds_of_residue_tests P y hrad hf p hc hdiv hR
  · intro s hs u hu hdeg hroot
    exact (nonzero_sheet_degree_le P s x y e hgen hxy hs u hu hroot).trans hdeg
  · exact fun s h => zero_sheet_degree_le P s x y w F hm hn hgen heq h

/-- Upper inequality in the local estimate, in the form used by late descent. -/
theorem fibre_excess_le (P : HeightOneSpectrum A)
    (x y : B) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [Module.Free A B] (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    {f : A} (hf : f ≠ 0) (p : A[X]) (hc : p.coeff 0 ≠ 0)
    (hdiv : aeval y p ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, p.coeff j ≠ 0 → ord P b ≤ ord P (p.coeff j)) ∧
      fibreOrder P (aeval y p) - Module.finrank A B * ord P b ≤
        p.natDegree * ord P f + m * (R : ℤ) * (ord P (p.coeff 0) - ord P b) := by
  obtain ⟨b, hb, hmin, _, hmax⟩ := fibre_excess_bounds P x y e w F hm hn hgen hxy heq hrad hf p hc hdiv hR
  exact ⟨b, hb, hmin, hmax⟩

/-- The finite fibre sum in the bound is the order of the integral norm.
No ramification assumption is needed for this identity. -/
theorem ord_intNorm_eq_fibreOrder
    [@Algebra.IsSeparable (FractionRing A) (FractionRing B) _ _ (FractionRing.liftAlgebra A (FractionRing B))]
    (P : HeightOneSpectrum A) (z : B) (hz : z ≠ 0) :
    ord P (Algebra.intNorm A B z) = fibreOrder P z := by
  classical
  let factors := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z} : Ideal B)
  let all : Finset (Ideal B) := Finset.univ.image (fun q : P.asIdeal.primesOver B => q.val)
  have hall (Q : Ideal B) : Q ∈ all ↔ Q ∈ P.asIdeal.primesOver B := by simp [all]
  have hcount (Q : P.asIdeal.primesOver B) : ord (above P Q) z = factors.count Q.val := by
    rw [ord, (above P Q).intValuation_if_neg hz, WithZero.log_exp, neg_neg,
      Ideal.count_associates_factors_eq (by simpa using hz) (above P Q).isPrime (above P Q).ne_bot]
  have hfilter : factors.toFinset.filter (fun Q => Q.under A = P.asIdeal) ⊆ all := by
    intro Q hQ
    obtain ⟨hq, hover⟩ := Finset.mem_filter.mp hQ
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hq)
    exact (hall Q).mpr ⟨Ideal.isPrime_of_prime hprime, ⟨hover.symm⟩⟩
  have hsum : ∑ Q ∈ factors.toFinset, (if Q.under A = P.asIdeal then factors.count Q * Q.inertiaDeg A else 0) =
      ∑ Q ∈ all, factors.count Q * Q.inertiaDeg A := by
    rw [← Finset.sum_filter]
    apply Finset.sum_subset hfilter
    intro Q hQ hn
    have hmem := (hall Q).mp hQ
    have hover : Q.under A = P.asIdeal := hmem.2.over.symm
    have hnf : Q ∉ factors := fun h => hn (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h, hover⟩)
    simp [Multiset.count_eq_zero.mpr hnf]
  change -WithZero.log _ = _
  rw [order_intNorm_eq_fibre_sum P hz]
  change (((∑ Q ∈ factors.toFinset, if Q.under A = P.asIdeal then
    factors.count Q * Q.inertiaDeg A else 0 : ℕ) : ℤ)) = _
  rw [hsum]
  dsimp only [all]
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  unfold fibreOrder
  push_cast
  exact Finset.sum_congr rfl fun Q _ => by rw [hcount, mul_comm]

/-- Both local inequalities for the order of the actual integral norm. -/
theorem intNorm_excess_bounds
    [@Algebra.IsSeparable (FractionRing A) (FractionRing B) _ _ (FractionRing.liftAlgebra A (FractionRing B))]
    (P : HeightOneSpectrum A)
    (x y : B) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [Module.Free A B] (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical)
    {f : A} (hf : f ≠ 0) (p : A[X]) (hc : p.coeff 0 ≠ 0)
    (hdiv : aeval y p ∣ algebraMap A B f) {R : ℕ} (hR : ord P f ≤ R) :
    ∃ b : A, b ≠ 0 ∧ (∀ j, p.coeff j ≠ 0 → ord P b ≤ ord P (p.coeff j)) ∧
      0 ≤ ord P (Algebra.intNorm A B (aeval y p)) - Module.finrank A B * ord P b ∧
      ord P (Algebra.intNorm A B (aeval y p)) - Module.finrank A B * ord P b ≤
        p.natDegree * ord P f + m * (R : ℤ) * (ord P (p.coeff 0) - ord P b) := by
  have hnz := ne_zero_of_dvd_ne_zero
    ((map_ne_zero_iff (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)).mpr hf) hdiv
  rw [ord_intNorm_eq_fibreOrder P _ hnz]
  exact fibre_excess_bounds P x y e w F hm hn hgen hxy heq hrad hf p hc hdiv hR

end
end HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess
