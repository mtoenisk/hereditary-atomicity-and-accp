import HereditaryAtomicity.ThirdParty.RiemannRoch.SeparableRelNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small divisors at a protected ordinary step

After factoring out the content at a closed point, the reduction of the remaining
polynomial is nonzero. At a nonzero lift its degree is too small to vanish.
At the single possible zero lift, vanishing uses up a zero of the constant
coefficient. These estimates are the local input for the small-divisor bound.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero BigOperators

namespace HereditaryAtomicity.CharTwoCounterexample

/-- In the old local DVR, extract the full common uniformizer power. At least
one remaining coefficient has nonzero residue. -/
theorem exists_content_normalization {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π) {p : A[X]} (hp : p ≠ 0) :
    ∃ (m : ℕ) (q : A[X]), p = C π ^ m * q ∧ q.map (IsLocalRing.residue A) ≠ 0 := by
  have hfin : FiniteMultiplicity (C π) p :=
    FiniteMultiplicity.of_not_isUnit (fun h => hπ.not_isUnit (isUnit_C.mp h)) hp
  obtain ⟨q, hq, hn⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, q, hq, fun hz => hn ((C_dvd_iff_dvd_coeff _ _).mpr ?_)⟩
  intro i
  have hi : IsLocalRing.residue A (q.coeff i) = 0 := by
    simpa only [coeff_map, coeff_zero] using congrArg (fun f => coeff f i) hz
  rw [IsLocalRing.residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton] at hi
  exact hi

/-- Vanishing orders of nonzero divisors are bounded by the order of the fixed element. -/
theorem order_le_of_dvd {B : Type*} [CommRing B] [IsDedekindDomain B]
    (Q : HeightOneSpectrum B) {x f : B} (hf : f ≠ 0) (hxf : x ∣ f) :
    -WithZero.log (Q.intValuation x) ≤ -WithZero.log (Q.intValuation f) := by
  obtain ⟨a, rfl⟩ := hxf
  have hx : x ≠ 0 := left_ne_zero_of_mul hf
  rw [neg_le_neg_iff, WithZero.log_le_log (Q.intValuation_ne_zero _ hf) (Q.intValuation_ne_zero _ hx),
    map_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Q.intValuation_le_one a)
    (zero_le : 0 ≤ Q.intValuation x)

/-- A zero of a raw coordinate bounds the exponent extracted at this step. -/
theorem coordinate_exponent_le_order {B : Type*} [CommRing B] [IsDedekindDomain B]
    (Q : HeightOneSpectrum B) {t f : B} (hf : f ≠ 0) (ht : t ≠ 0) (hzero : t ∈ Q.asIdeal)
    {a : ℕ} (hdiv : t ^ a ∣ f) : (a : ℤ) ≤ -WithZero.log (Q.intValuation f) := by
  have hlt := (Q.intValuation_lt_one_iff_mem _).mpr hzero
  have hlog := (WithZero.log_lt_log (Q.intValuation_ne_zero _ ht) one_ne_zero).mpr hlt
  rw [WithZero.log_one] at hlog
  have hstep : 1 ≤ -WithZero.log (Q.intValuation t) := by omega
  have h := order_le_of_dvd Q hf hdiv
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul, ← mul_neg] at h
  exact (by simpa using mul_le_mul_of_nonneg_left hstep (Int.natCast_nonneg a) :
    (a : ℤ) ≤ a * (-WithZero.log (Q.intValuation t))).trans h

/-- After pulling out a uniformizer power, the order equals the content
exactly when the remaining factor has nonzero residue. In particular this
tests the original nonzero constant coefficient on the zero sheet. -/
theorem scaled_order_eq_iff_residue_ne_zero {B : Type*} [CommRing B]
    [IsDedekindDomain B] (Q : HeightOneSpectrum B) (π : B)
    (hπ : Q.intValuation π = WithZero.exp (-1 : ℤ)) (m : ℕ) {z : B} (hz : z ≠ 0) :
    -WithZero.log (Q.intValuation (π ^ m * z)) = m ↔
      algebraMap B Q.asIdeal.ResidueField z ≠ 0 := by
  have hv := Q.intValuation_ne_zero z hz
  rw [map_mul, map_pow, hπ, WithZero.log_mul (pow_ne_zero m WithZero.exp_ne_zero) hv,
    WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul]
  rw [ne_eq, Ideal.algebraMap_residueField_eq_zero, ← HeightOneSpectrum.intValuation_eq_one_iff]
  constructor
  · intro h
    have hlog : WithZero.log (Q.intValuation z) = 0 := by linarith
    simpa only [WithZero.exp_log hv, WithZero.exp_zero] using congrArg WithZero.exp hlog
  · intro h
    rw [h, WithZero.log_one]
    ring

section Residues

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A reduced polynomial of degree strictly below the protected residue degree
cannot vanish at the new coordinate. -/
theorem reduced_eval_ne_zero {p : k[X]} {r : E} (hp : p ≠ 0)
    (hdeg : p.natDegree < (minpoly k r).natDegree) : aeval r p ≠ 0 := by
  intro hzero
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd (minpoly.dvd k r hzero) hp)

/-- Reduction of the normalized polynomial computes its actual valuation at a
height-one prime of the new affine ring, or of its localization. -/
theorem intValuation_normalized_eval_eq_one {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] (Q : HeightOneSpectrum B) [Algebra k Q.asIdeal.ResidueField]
    (ι : A →+* B) (ρ : A →+* k)
    (hcomm : (algebraMap B Q.asIdeal.ResidueField).comp ι =
      (algebraMap k Q.asIdeal.ResidueField).comp ρ)
    (p : A[X]) (t : B) (hn : aeval (algebraMap B Q.asIdeal.ResidueField t) (p.map ρ) ≠ 0) :
    Q.intValuation (p.eval₂ ι t) = 1 := by
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  rw [← Ideal.algebraMap_residueField_eq_zero]
  rw [hom_eval₂, hcomm, ← eval₂_map]
  exact hn

/-- The exact order at a protected nonzero sheet after pulling out the common
uniformizer power. The uniformizer has order one upstairs by unramifiedness. -/
theorem order_eval_eq_content_of_residue_degree {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] (Q : HeightOneSpectrum B) [Algebra k Q.asIdeal.ResidueField]
    (ι : A →+* B) (ρ : A →+* k)
    (hcomm : (algebraMap B Q.asIdeal.ResidueField).comp ι =
      (algebraMap k Q.asIdeal.ResidueField).comp ρ)
    (p : A[X]) (t π : B) (m : ℕ) (hπ : Q.intValuation π = WithZero.exp (-1 : ℤ))
    (hp : p.map ρ ≠ 0)
    (hd : (p.map ρ).natDegree < (minpoly k (algebraMap B Q.asIdeal.ResidueField t)).natDegree) :
    -WithZero.log (Q.intValuation (π ^ m * p.eval₂ ι t)) = m := by
  have hunit := intValuation_normalized_eval_eq_one Q ι ρ hcomm p t (reduced_eval_ne_zero hp hd)
  rw [map_mul, hunit, mul_one, map_pow, hπ, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul]
  ring

end Residues

open UniqueFactorizationMonoid

open scoped Classical in
/-- The order of the actual integral norm at a principal divisor is a sum
over the prime factors upstairs, counted with inertia degrees. -/
theorem order_intNorm_eq_fibre_sum {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [@Algebra.IsSeparable (FractionRing A) (FractionRing B) _ _
      (FractionRing.liftAlgebra A (FractionRing B))]
    (P : HeightOneSpectrum A) {x : B} (hx : x ≠ 0) :
    -WithZero.log (P.intValuation (Algebra.intNorm A B x)) =
      ((∑ Q ∈ (normalizedFactors (Ideal.span {x} : Ideal B)).toFinset,
        if Q.under A = P.asIdeal then
          (normalizedFactors (Ideal.span {x} : Ideal B)).count Q * Q.inertiaDeg A else 0 : ℕ) : ℤ) := by
  classical
  let w : Ideal A → ℕ := fun Q => if Q = P.asIdeal then 1 else 0
  have count (s : Multiset (Ideal A)) : (s.map w).sum = s.count P.asIdeal := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a = P.asIdeal
      · subst a
        simp [w, ih, Nat.add_comm]
      · simp [w, ha, Ne.symm ha, ih]
  have h := Ideal.sum_normalizedFactors_relNorm_of_isSeparable (Ideal.span {x}) (by simpa using hx) w
  rw [Ideal.relNorm_singleton, count, Finset.sum_multiset_map_count] at h
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have hn : Algebra.intNorm A B x ≠ 0 := Algebra.intNorm_ne_zero.mpr hx
  rw [P.intValuation_if_neg hn, WithZero.log_exp, neg_neg, Ideal.count_associates_factors_eq
    (by simpa using hn) P.isPrime P.ne_bot, h]
  norm_cast
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hQ : Q.under A = P.asIdeal <;> simp [w, hQ]

/-- Local norm estimate over one old point. The closed lifts may have different
residue fields. Their multiplicities exceed the content only on a zero sheet,
whose residue degree is one; the fixed divisor bounds those multiplicities. -/
theorem fibre_order_sum_bounds {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Algebra k (E i)]
    (r : (i : ι) → E i) (p : k[X]) (hp : p ≠ 0)
    (d : ι → ℕ) (v : ι → ℤ) (M R : ℕ) (m c : ℤ)
    (hm : 0 ≤ m) (hc : m ≤ c) (hdegree : ∑ i, d i = M)
    (hmin : ∀ i, m ≤ v i) (hbound : ∀ i, v i ≤ R)
    (hres : ∀ i, (aeval (r i) p ≠ 0) → v i = m)
    (hprotected : ∀ i, r i ≠ 0 → p.natDegree < (minpoly k (r i)).natDegree)
    (hsimple : ∀ i, r i = 0 → d i = 1)
    (hunique : ∀ i j, r i = 0 → r j = 0 → i = j)
    (hconstant : c = m → p.coeff 0 ≠ 0) :
    (M : ℤ) * m ≤ ∑ i, (d i : ℤ) * v i ∧
      ∑ i, (d i : ℤ) * v i ≤ (M : ℤ) * m + R * (c - m) := by
  classical
  have hbase : ∑ i, (d i : ℤ) * m = (M : ℤ) * m := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hdegree]
  have hnonzero (i) (hi : r i ≠ 0) : v i = m :=
    hres i (reduced_eval_ne_zero hp (hprotected i hi))
  have hsplit : ∑ i, (d i : ℤ) * v i =
      (M : ℤ) * m + ∑ i, (d i : ℤ) * (v i - m) := by
    rw [← hbase, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · rw [← hbase]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmin i) (by positivity)
  · rw [hsplit]
    apply add_le_add_right
    by_cases hex : ∃ i, r i = 0
    · obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · rw [hsimple j hj, Nat.cast_one, one_mul]
        by_cases hcm : c = m
        · have hres0 : aeval (r j) p ≠ 0 := by
            rw [hj, ← coeff_zero_eq_aeval_zero']
            simpa only [map_zero] using (algebraMap k (E j)).injective.ne (hconstant hcm)
          simp [hres j hres0, hcm]
        · have hdiff : 1 ≤ c - m := by omega
          have hR : (R : ℤ) ≤ R * (c - m) := by
            simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (R : ℤ)))
          exact (sub_le_self _ hm).trans ((hbound j).trans hR)
      · intro i _ hij
        have hi : r i ≠ 0 := fun h => hij (hunique i j h hj)
        simp [hnonzero i hi]
      · simp
    · have hz (i) : v i = m := hnonzero i (fun h => hex ⟨i, h⟩)
      simpa only [hz, sub_self, mul_zero, Finset.sum_const_zero]
        using (mul_nonneg (by positivity : 0 ≤ (R : ℤ)) (sub_nonneg.mpr hc))

/-- The contribution to the zero-divisor degree of the indicated finite set
of old places. The weight of each place is its degree over the constants. -/
def weightedPlaceOrder {ι : Type*} (places : Finset ι) (degree : ι → ℕ)
    (order : ι → ℤ) : ℤ :=
  ∑ P ∈ places, (degree P : ℤ) * order P

/-- Summing the local norm estimates for small divisors gives the unnormalized
degree bounds. The norm counts each upstairs order with its residue degree. -/
theorem weighted_norm_order_bounds {ι : Type*} (places : Finset ι) (degree : ι → ℕ)
    (M R : ℕ) (m c N : ι → ℤ)
    (hlower : ∀ P ∈ places, m P * M ≤ N P)
    (hupper : ∀ P ∈ places, N P ≤ m P * M + R * (c P - m P)) :
    weightedPlaceOrder places degree m * M ≤ weightedPlaceOrder places degree N ∧
      weightedPlaceOrder places degree N ≤ weightedPlaceOrder places degree m * M +
        R * (weightedPlaceOrder places degree c - weightedPlaceOrder places degree m) := by
  constructor
  · simp only [weightedPlaceOrder, Finset.sum_mul]
    exact Finset.sum_le_sum fun P hP => by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hlower P hP) (Int.natCast_nonneg (degree P))
  · simp only [weightedPlaceOrder, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro P hP
    have h := mul_le_mul_of_nonneg_left (hupper P hP) (Int.natCast_nonneg (degree P))
    linarith only [h, show (degree P : ℤ) * (m P * M + R * (c P - m P)) =
        (degree P * m P) * M + R * (degree P * c P - degree P * m P) by ring]

/-- The one-step degree pinch forces the actual polynomial cofactor to be
constant. Pole orders upstairs are measured in the discrete units at the new
place, so the old orders in the term bound carry the ramification index `M`.
The finite place set only has to see all zeros of the norm. Coefficient
divisor degrees on that set may be smaller than their pole orders. -/
theorem eq_C_of_local_norm_bounds {ι A : Type*} [CommRing A]
    (places : Finset ι) (degree : ι → ℕ) (p : A[X]) (hc : p.coeff 0 ≠ 0)
    (M R : ℕ) (hRM : R < M) (δ : ℤ) (hδ : 0 < δ)
    (m normOrder : ι → ℤ) (coeffOrder : ℕ → ι → ℤ) (oldPole : A → ℤ)
    (hmin : ∀ j ∈ p.support, ∀ P ∈ places, m P ≤ coeffOrder j P)
    (hcoeff : ∀ j ∈ p.support,
      weightedPlaceOrder places degree (coeffOrder j) ≤ oldPole (p.coeff j))
    (hterm : ∀ j ∈ p.support, oldPole (p.coeff j) * M + j * δ ≤
      weightedPlaceOrder places degree normOrder)
    (hlower : ∀ P ∈ places, m P * M ≤ normOrder P)
    (hupper : ∀ P ∈ places, normOrder P ≤ m P * M + R * (coeffOrder 0 P - m P)) :
    p = C (p.coeff 0) := by
  let b := weightedPlaceOrder places degree m
  let c := weightedPlaceOrder places degree (coeffOrder 0)
  let z := weightedPlaceOrder places degree normOrder
  have hc0 : 0 ∈ p.support := mem_support_iff.mpr hc
  have hcontent {j : ℕ} (hj : j ∈ p.support) :
      b ≤ weightedPlaceOrder places degree (coeffOrder j) :=
    Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hmin j hj P hP) (Int.natCast_nonneg (degree P))
  have hbc : b ≤ c := hcontent hc0
  have hcz : c * M ≤ z := by
    have h := mul_le_mul_of_nonneg_right (hcoeff 0 hc0) (Int.natCast_nonneg M)
    exact h.trans (by simpa only [Nat.cast_zero, zero_mul, add_zero] using hterm 0 hc0)
  have hupperZ : z ≤ b * M + R * (c - b) :=
    (weighted_norm_order_bounds places degree M R m (coeffOrder 0) normOrder hlower hupper).2
  have heq : c = b := by
    by_contra hne
    have hdiff : 0 < c - b := sub_pos.mpr (lt_of_le_of_ne hbc (Ne.symm hne))
    have hratio : (R : ℤ) < M := by exact_mod_cast hRM
    have hstrict := mul_lt_mul_of_pos_right hratio hdiff
    nlinarith only [hcz, hupperZ, hstrict]
  have hz : z ≤ b * M := by simpa only [heq, sub_self, mul_zero, add_zero] using hupperZ
  ext j
  rcases j with _ | j
  · simp
  · rw [coeff_C_succ]
    by_contra hj
    have hmem : j + 1 ∈ p.support := mem_support_iff.mpr hj
    have hco := (hcontent hmem).trans (hcoeff _ hmem)
    have hle := mul_le_mul_of_nonneg_right hco (Int.natCast_nonneg M)
    have hpos : 0 < ((j + 1 : ℕ) : ℤ) * δ := mul_pos (by positivity) hδ
    linarith only [hle, hpos, (hterm _ hmem).trans hz]

/-- At the totally ramified infinity, the nonzero terms of a polynomial of
degree below `M` have distinct values. The image of the new coordinate's
integer pole order is a unit modulo `M`, while every old order scales by `M`.
Thus the pole of each individual term is at most the pole of the evaluation. -/
theorem term_pole_le_eval_pole {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (hφ : Function.Injective φ) (v : Valuation K ℤᵐ⁰)
    (t : K) (ht : t ≠ 0) (M : ℕ) (oldPole : A → ℤ)
    (hscale : ∀ a ≠ 0, WithZero.log (v (φ a)) = oldPole a * M)
    (hcoprime : IsUnit ((WithZero.log (v t) : ℤ) : ZMod M))
    (p : A[X]) (hdeg : p.natDegree < M) {j : ℕ} (hj : j ∈ p.support) :
    oldPole (p.coeff j) * M + j * WithZero.log (v t) ≤
      WithZero.log (v (p.eval₂ φ t)) := by
  classical
  let term (i : ℕ) := φ (p.coeff i) * t ^ i
  have hunit (i : ℕ) (hi : i ∈ p.support) : v (term i) ≠ 0 :=
    v.ne_zero_iff.mpr (mul_ne_zero ((map_ne_zero_iff φ hφ).mpr (mem_support_iff.mp hi))
      (pow_ne_zero _ ht))
  have hlog (i : ℕ) (hi : i ∈ p.support) :
      WithZero.log (v (term i)) =
        oldPole (p.coeff i) * M + i * WithZero.log (v t) := by
    have hcoeff := v.ne_zero_iff.mpr ((map_ne_zero_iff φ hφ).mpr (mem_support_iff.mp hi))
    simp only [term, map_mul, map_pow, WithZero.log_mul hcoeff
      (pow_ne_zero _ (v.ne_zero_iff.mpr ht)), hscale _ (mem_support_iff.mp hi),
      WithZero.log_pow, nsmul_eq_mul]
  have hinj {i k : ℕ} (hi : i ∈ p.support) (hk : k ∈ p.support)
      (he : v (term i) = v (term k)) : i = k := by
    have h := congrArg WithZero.log he
    rw [hlog _ hi, hlog _ hk] at h
    have hmod := congrArg (fun n : ℤ => (n : ZMod M)) h
    push_cast at hmod
    simp only [ZMod.natCast_self, mul_zero, zero_add] at hmod
    have heq : (i : ZMod M) = k := hcoprime.mul_right_cancel hmod
    simpa only [ZMod.val_natCast_of_lt ((le_natDegree_of_mem_supp _ hi).trans_lt hdeg),
      ZMod.val_natCast_of_lt ((le_natDegree_of_mem_supp _ hk).trans_lt hdeg)] using
      congrArg ZMod.val heq
  obtain ⟨k, hk, hmax⟩ := p.support.exists_max_image (fun i => v (term i)) ⟨j, hj⟩
  have hsum : v (p.eval₂ φ t) = v (term k) := by
    rw [eval₂_eq_sum, sum_def]
    apply v.map_sum_eq_of_lt hk
    intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_le_of_ne (hmax _ hi) (fun h => hne (Finset.mem_singleton.mpr (hinj hi hk h)))
  rw [← hlog j hj, hsum]
  exact (WithZero.log_le_log (hunit j hj) (hunit k hk)).mpr (hmax j hj)

/-- For a small evaluation, the power-basis expansion has degree below
`M - 1`. Remove its full power of the coordinate by root multiplicity at
zero. The cofactor keeps the strict degree bound and has nonzero constant
coefficient, as required for the protected residue and norm estimates. -/
theorem exists_ordinary_cofactor_of_pole_lt {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
    (φ : A →+* K) (hφ : Function.Injective φ) (v : Valuation K ℤᵐ⁰)
    (t : K) (ht : t ≠ 0) (M : ℕ) (oldPole : A → ℤ)
    (hscale : ∀ a ≠ 0, WithZero.log (v (φ a)) = oldPole a * M)
    (hcoprime : IsUnit ((WithZero.log (v t) : ℤ) : ZMod M))
    (hpole : 0 < WithZero.log (v t)) (haffine : ∀ a ≠ 0, 0 ≤ oldPole a)
    (p : A[X]) (hp : p ≠ 0) (hdeg : p.natDegree < M)
    (hcut : WithZero.log (v (p.eval₂ φ t)) < ((M - 1 : ℕ) : ℤ) * WithZero.log (v t)) :
    p.natDegree < M - 1 ∧ ∃ (a : ℕ) (q : A[X]), p = X ^ a * q ∧
      q.coeff 0 ≠ 0 ∧ q.natDegree < M - 1 ∧ p.eval₂ φ t = t ^ a * q.eval₂ φ t := by
  have hmem := natDegree_mem_support_of_nonzero hp
  have hterm := term_pole_le_eval_pole φ hφ v t ht M oldPole hscale hcoprime p hdeg hmem
  have hnonneg := mul_nonneg (haffine _ (mem_support_iff.mp hmem)) (Int.natCast_nonneg M)
  have hlt : p.natDegree < M - 1 := by
    by_contra! hge
    have hge' : ((M - 1 : ℕ) : ℤ) ≤ p.natDegree := by exact_mod_cast hge
    linarith only [hnonneg, hterm, hcut, mul_le_mul_of_nonneg_right hge' hpole.le]
  obtain ⟨q, hq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hq hndvd
  have hc := mt X_dvd_iff.mpr hndvd
  have hqne : q ≠ 0 := fun h => hc (by simp [h])
  refine ⟨hlt, p.rootMultiplicity 0, q, hq, hc, ?_, ?_⟩
  · have hdegrees := congrArg natDegree hq
    rw [natDegree_X_pow_mul _ hqne] at hdegrees
    omega
  · conv_lhs => rw [hq]
    simp

end HereditaryAtomicity.CharTwoCounterexample
