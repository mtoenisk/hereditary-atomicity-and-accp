import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
import HereditaryAtomicity.CharTwoCounterexample.OrdinaryField

/-!
# The Newton side of the ordinary two-generator cover

For the relation `xy = e`, the ratio eliminant has constant coefficient
`e^m` and its intermediate terms have exponents `m+b`. A single lower
Newton side of reduced denominator `m+n` accounts for the whole degree at
infinity. The coefficient bounds are non-strict as in the curve construction.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity

open OrdinaryPresentation
open CharTwoCounterexample.OrdinaryCover

/-- No interior integral lattice point lies on a Newton side of primitive
slope. Thus a weak coefficient bound at an interior index is strict. -/
theorem strict_interior_of_primitive_side {M i : ℕ} {a e : ℤᵐ⁰}
    (hi : 0 < i) (hiM : i < M) (hc : M.Coprime e.log.natAbs)
    (h : a ^ M ≤ e ^ (M - i)) : a ^ M < e ^ (M - i) := by
  apply lt_of_le_of_ne h
  intro heq
  have hd := congrArg (fun x : ℤᵐ⁰ => x.log.natAbs) heq
  simp only [WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hd
  have hdiv : M ∣ M - i := hc.dvd_of_dvd_mul_right ⟨_, hd.symm⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hiM) hdiv
  omega

section Field

variable {K : Type*} [Field K]

/-- The growth condition on the prime gives the precise coprimality
required at the constant coefficient, whose pole is `m` times the old pole. -/
theorem coprime_constant_pole_of_prime (v : Valuation K ℤᵐ⁰)
    {M m : ℕ} {e : K} (hprime : M.Prime) (hm : 0 < m)
    (hpole : 0 < (v e).log.natAbs) (hbound : m * (v e).log.natAbs < M) :
    M.Coprime (v (e ^ m)).log.natAbs := by
  rw [map_pow, WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  apply hprime.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hm hpole) hbound

/-- The coefficient inequalities of the ordinary cover, in multiplicative
discrete-valuation notation; the constant of `F-C w` is included. -/
def CoefficientSide (v : Valuation K ℤᵐ⁰) (e w : K) (F : K[X]) (m n : ℕ) : Prop :=
  ∀ b ∈ (F - C w).support, v ((F - C w).coeff b) ^ (m+n) ≤ v (e ^ m) ^ (n-b)

/-- In old pole units the coefficient of exponent `b` is bounded by
`(n-b)mP/(m+n)`, where `P` is the pole of `e`. Division occurs in the
rationals and does not require a root of the uniformizer in the value group. -/
theorem coefficientSide_of_pole_bounds (v : Valuation K ℤᵐ⁰) {e w : K} {F : K[X]}
    {m n : ℕ} (hmn : 0 < m+n) (he : e ≠ 0)
    (hbound : ∀ b ∈ (F-C w).support,
      ((v ((F-C w).coeff b)).log : ℚ) ≤ (n-b : ℕ) * (m * ((v e).log : ℚ)) / (m+n)) :
    CoefficientSide v e w F m n := by
  intro b hb
  have hden : (0 : ℚ) < m+n := by exact_mod_cast hmn
  have h := (le_div_iff₀ hden).mp (hbound b hb)
  apply (WithZero.log_le_log (pow_ne_zero _ ((map_ne_zero v).mpr (mem_support_iff.mp hb)))
    (pow_ne_zero _ ((map_ne_zero v).mpr (pow_ne_zero _ he)))).mp
  simp only [map_pow, WithZero.log_pow, Int.nsmul_eq_mul]
  rw [mul_comm (↑(m+n) : ℤ)]
  exact_mod_cast h

/-- For an interior index of the eliminant either its coefficient is zero
or the new exponent is shifted by exactly `m`. -/
theorem ratioEliminant_side (v : Valuation K ℤᵐ⁰) {e w : K} {F : K[X]} {m n : ℕ}
    (hside : CoefficientSide v e w F m n) {i : ℕ} (hi : 0 < i) (hiM : i < m+n) :
    v ((ratioEliminant e w F m n).coeff i) ^ (m+n) ≤ v (e ^ m) ^ (m+n-i) := by
  have hc : (ratioEliminant e w F m n).coeff i =
      if m ≤ i then (F - C w).coeff (i-m) else 0 := by
    simp only [ratioEliminant, coeff_add, coeff_X_pow, hiM.ne, coeff_C, hi.ne', ite_false,
      zero_add, add_zero, coeff_X_pow_mul']
  rw [hc]
  split_ifs with hmi
  · by_cases hmem : i-m ∈ (F-C w).support
    · exact (show n - (i-m) = m+n-i by omega) ▸ hside _ hmem
    · rw [notMem_support_iff.mp hmem, map_zero, zero_pow (by omega : m+n ≠ 0)]
      exact zero_le
  · rw [map_zero, zero_pow (by omega : m+n ≠ 0)]
    exact zero_le

/-- Irreducibility of the actual ratio eliminant, over any discretely valued
coefficient field with the required primitive slope. -/
theorem irreducible_ratioEliminant (v : Valuation K ℤᵐ⁰) {e w : K} {F : K[X]} {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime (v (e ^ m)).log.natAbs) (hside : CoefficientSide v e w F m n) :
    Irreducible (ratioEliminant e w F m n) := by
  have hdeg := isMonicOfDegree_ratioEliminant e w F (m := m) hF
  have hc := coeff_zero_ratioEliminant e w F (n := n) hm
  apply irreducible_of_primitive_newton_side v _ hdeg.monic hdeg.natDegree_eq (by omega)
  · rw [hc]
    exact pow_ne_zero _ he
  · rwa [hc]
  · intro i hi hiM
    rw [hc]
    exact ratioEliminant_side v hside hi hiM

/-- Over a characteristic-`p` field an irreducible polynomial of degree
prime to `p` is separable. -/
theorem separable_of_not_dvd_natDegree {p : ℕ} [CharP K p] {q : K[X]}
    (h : Irreducible q) (hn : ¬ p ∣ q.natDegree) : q.Separable := by
  rcases separable_or p h with hs | ⟨_, g, _, hg⟩
  · exact hs
  · exfalso
    apply hn
    rw [← hg, natDegree_expand]
    exact dvd_mul_left _ _

/-- Rearrange the eliminant at a root into the leading term and the
strictly interior terms. This equation is also valid for a root obtained
by mapping the two-generator affine presentation into a field. -/
theorem root_equation {L : Type*} [Field L] [Algebra K L] {e w : K}
    {F : K[X]} {m n : ℕ} {y : L} (hy : aeval y (ratioEliminant e w F m n) = 0) :
    algebraMap K L (-(e ^ m)) = y ^ (m+n) +
      ∑ b ∈ (F-C w).support, algebraMap K L ((F-C w).coeff b) * y ^ (m+b) := by
  let G := F-C w
  have hsum : y ^ m * aeval y G =
      ∑ b ∈ G.support, algebraMap K L (G.coeff b) * y ^ (m+b) := by
    rw [aeval_def, eval₂_eq_sum]
    change y ^ m * (∑ b ∈ G.support, algebraMap K L (G.coeff b) * y ^ b) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [pow_add]
    ring
  change aeval y (X ^ (m+n) + X^m * G + C (e^m)) = 0 at hy
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hy
  rw [← hsum, map_neg, map_pow]
  linear_combination -hy

private theorem strict_shifted_side (v : Valuation K ℤᵐ⁰) {e w : K} {F : K[X]}
    {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (hcop : (m+n).Coprime (v (e^m)).log.natAbs) (hside : CoefficientSide v e w F m n)
    {b : ℕ} (hb : b ∈ (F-C w).support) :
    v ((F-C w).coeff b) ^ (m+n) < v (-(e^m)) ^ (m+n-(m+b)) := by
  have hdeg : (F-C w).natDegree < n := (natDegree_sub_C (p := F)) ▸ hF
  have hbn := (le_natDegree_of_mem_supp b hb).trans_lt hdeg
  rw [v.map_neg]
  apply strict_interior_of_primitive_side (by omega) (by omega) hcop
  simpa only [show m+n-(m+b) = n-b by omega] using hside b hb

/-- At any prolongation of the old discrete place the eliminant forces both
coordinate values. The equations are denominator-free in the value group. -/
theorem coordinate_values {L : Type*} [Field L] [Algebra K L]
    (v : Valuation K ℤᵐ⁰) (u : Valuation L ℤᵐ⁰) {ram : ℕ} (hr : 0 < ram)
    (hbase : ∀ a : K, u (algebraMap K L a) = v a ^ ram)
    {e w : K} {F : K[X]} {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime (v (e^m)).log.natAbs) (hside : CoefficientSide v e w F m n)
    {x y : L} (hxy : x*y = algebraMap K L e)
    (hrel : x^m + y^n + F.aeval y = algebraMap K L w) :
    u y ^ (m+n) = u (algebraMap K L e) ^ m ∧ u x ^ (m+n) = u (algebraMap K L e) ^ n := by
  have hdeg : (F-C w).natDegree < n := (natDegree_sub_C (p := F)) ▸ hF
  have he0 : 0 < u (algebraMap K L (-(e^m))) :=
    pos_iff_ne_zero.mpr (by simp [he])
  have hyval : u y ^ (m+n) = u (algebraMap K L (-(e^m))) :=
    root_value_pow_eq_of_single_side u (F-C w).support
      (fun b => algebraMap K L ((F-C w).coeff b)) (fun b => m+b) he0
      (fun b hb => Nat.add_lt_add_left ((le_natDegree_of_mem_supp b hb).trans_lt hdeg) m)
      (fun b hb => by
        rw [hbase, hbase, pow_right_comm (v _) _ (m+n), pow_right_comm (v _) _ (m+n-(m+b))]
        exact pow_lt_pow_left₀ (strict_shifted_side v hm hF hcop hside hb) zero_le hr.ne')
      (root_equation (aeval_ratioEliminant e w F hxy hrel))
  have hy' : u y ^ (m+n) = u (algebraMap K L e) ^ m := by
    simpa only [map_neg, u.map_neg, map_pow] using hyval
  refine ⟨hy', ?_⟩
  have hne : u y ^ (m+n) ≠ 0 := hy' ▸ pow_ne_zero _ (by simp [he])
  apply mul_right_cancel₀ hne
  calc
    _ = (u (algebraMap K L e)) ^ (m+n) := by rw [← mul_pow, ← u.map_mul, hxy]
    _ = _ := by rw [hy', pow_add, mul_comm]

/-- The normalized pole sizes, expressed in the original place's units.
They are unchanged if the entire size function is scaled. -/
theorem normalized_coordinate_poles {L : Type*} [Field L] [Algebra K L]
    (v : Valuation K ℤᵐ⁰) (u : Valuation L ℤᵐ⁰) {ram : ℕ} (hr : 0 < ram)
    (hbase : ∀ a : K, u (algebraMap K L a) = v a ^ ram)
    {e w : K} {F : K[X]} {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime (v (e^m)).log.natAbs) (hside : CoefficientSide v e w F m n)
    {x y : L} (hxy : x*y = algebraMap K L e)
    (hrel : x^m + y^n + F.aeval y = algebraMap K L w) :
    ((u y).log : ℚ) / ram = (m : ℚ) * (v e).log / (m+n) ∧
    ((u x).log : ℚ) / ram = (n : ℚ) * (v e).log / (m+n) := by
  obtain ⟨hy,hx⟩ := coordinate_values v u hr hbase hm hF he hcop hside hxy hrel
  have normalize {t : L} {a : ℕ} (h : u t ^ (m+n) = u (algebraMap K L e) ^ a) :
      ((u t).log : ℚ) / ram = (a : ℚ) * (v e).log / (m+n) := by
    rw [hbase] at h
    have hh := congrArg WithZero.log h
    simp only [WithZero.log_pow, Int.nsmul_eq_mul, Nat.cast_add] at hh
    have hq : ((m : ℚ)+n) * ((u t).log : ℚ) = a * (ram * ((v e).log : ℚ)) := by
      exact_mod_cast hh
    have hram : (ram : ℚ) ≠ 0 := by positivity
    have hmn : (m : ℚ) + n ≠ 0 := by positivity
    field_simp
    linarith only [hq]
  exact ⟨normalize hy, normalize hx⟩

/-- The quotient by the actual ratio eliminant is a separable field of
degree `m+n`. In the finite normalization of the original place chart it
has one prime of ramification index `m+n` and residue degree one. -/
theorem generic_field_at_infinity {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (v : HeightOneSpectrum A) {e w : K} {F : K[X]} {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (he : e ≠ 0) (hpole : 0 < ((v.valuation K) e).log.natAbs)
    (hprime : (m+n).Prime) (hne : p ≠ m+n) (hbound : m * ((v.valuation K) e).log.natAbs < m+n)
    (hside : CoefficientSide (v.valuation K) e w F m n) :
    let L := AdjoinRoot (ratioEliminant e w F m n)
    Algebra.IsSeparable K L ∧ Module.finrank K L = m+n ∧
      ∃ q : v.asIdeal.primesOver (integralClosure A L),
        q.1.ramificationIdx A = m+n ∧ q.1.inertiaDeg A = 1 ∧
        ∀ q' : v.asIdeal.primesOver (integralClosure A L), q' = q := by
  let P := ratioEliminant e w F m n
  let L := AdjoinRoot P
  have hcop := coprime_constant_pole_of_prime (v.valuation K) hprime hm hpole hbound
  have hirr : Irreducible P := irreducible_ratioEliminant (v.valuation K) hm hF he hcop hside
  let : Fact (Irreducible P) := ⟨hirr⟩
  have hP := isMonicOfDegree_ratioEliminant e w F (m := m) hF
  have hsep : P.Separable := by
    apply separable_of_not_dvd_natDegree hirr
    rw [show P.natDegree = m+n from hP.natDegree_eq, Nat.dvd_prime hprime]
    exact fun h => h.elim hp.ne_one hne
  obtain ⟨hsepL, hrank⟩ := adjoinRoot_separable_and_finrank P hP.monic hsep
  let : Algebra.IsSeparable K L := hsepL
  let : FiniteDimensional K L := hP.monic.finite_adjoinRoot
  have hdegL : Module.finrank K L = m+n := hrank.trans hP.natDegree_eq
  refine ⟨hsepL, hdegL, ?_⟩
  let t : L := AdjoinRoot.root P
  have ht : aeval t P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hdeg : (F-C w).natDegree < n := (natDegree_sub_C (p := F)) ▸ hF
  have he0 : 0 < v.valuation K (-(e^m)) := pos_iff_ne_zero.mpr (by simp [he])
  have hc : (m+n).Coprime ((v.valuation K) (-(e^m))).log.natAbs := by
    simpa only [(v.valuation K).map_neg] using hcop
  exact (normalization_place_of_single_side v (F-C w).support (F-C w).coeff (fun b => m+b)
    he0 hc (fun b hb => Nat.add_lt_add_left ((le_natDegree_of_mem_supp b hb).trans_lt hdeg) m)
    (fun _ hb => strict_shifted_side _ hm hF hcop hside hb) (root_equation ht)).2 hdegL.le

end Field

end HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity
