import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeneric
import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
import Mathlib.Data.ZMod.Units

/-! # The ordinary boundary of an invertible-ideal step

The Newton side at the pole of H^q is primitive even when H has no ℓth
root in the base field. The normal boundary chart of the ratio field has
one prolongation. Its valuation makes the ratio a generator of the new
pole classes modulo the degree.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open CharTwoCounterexample.OrdinaryCover

variable {K : Type*} [Field K]

private theorem side_strict (v : Valuation K ℤᵐ⁰) {H W : K} {Q : K[X]} {m n q : ℕ}
    (hm : 0 < m) (hQ : Q.natDegree < n) (hprim : (m+n).Coprime (v (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q - C W).support, v ((Q - C W).coeff j) ^ (m+n) ≤ v (H^q) ^ (n-j))
    {i : ℕ} (hi : i ∈ (Q - C W).support) :
    v ((Q-C W).coeff i)^(m+n) < v (-(H^q))^(m+n-(m+i)) := by
  have hd : (Q-C W).natDegree < n := (natDegree_sub_C (p := Q)) ▸ hQ
  have hi' := (le_natDegree_of_mem_supp i hi).trans_lt hd
  rw [v.map_neg]
  apply OrdinaryInfinity.strict_interior_of_primitive_side (by omega) (by omega) hprim
  simpa only [show m+n-(m+i)=n-i by omega] using hside i hi

private theorem equation_of_ratio_root {E : Type*} [Field E] [Algebra K E]
    {H W : K} {Q : K[X]} {m n q : ℕ} {y : E}
    (hy : aeval y (eliminant H W Q m n q) = 0) :
    algebraMap K E (-(H^q)) = y^(m+n) +
      ∑ i ∈ (Q-C W).support, algebraMap K E ((Q-C W).coeff i)*y^(m+i) := by
  let G := Q-C W
  have hsum : y^m * aeval y G = ∑ i ∈ G.support, algebraMap K E (G.coeff i)*y^(m+i) := by
    rw [aeval_def, eval₂_eq_sum]
    change y^m * (∑ i ∈ G.support, algebraMap K E (G.coeff i)*y^i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  change aeval y (X^(m+n) + X^m*G + C (H^q)) = 0 at hy
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hy
  rw [← hsum, map_neg, map_pow]
  linear_combination -hy

/-- In the new boundary's own integer units the ratio has precisely the old
pole of H^q. The primitive slope therefore gives its primitive residue class. -/
theorem ratio_log_of_total_ramification {E : Type*} [Field E] [Algebra K E]
    (v : Valuation K ℤᵐ⁰) (u : Valuation E ℤᵐ⁰) {H W : K} {Q : K[X]} {m n q : ℕ}
    (hm : 0 < m) (hQ : Q.natDegree < n) (hH : H ≠ 0)
    (hprim : (m+n).Coprime (v (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q-C W).support, v ((Q-C W).coeff j)^(m+n) ≤ v (H^q)^(n-j))
    (hbase : ∀ a : K, u (algebraMap K E a) = v a ^ (m+n))
    {y : E} (hy : aeval y (eliminant H W Q m n q) = 0) :
    (u y).log = (v (H^q)).log ∧ IsUnit ((u y).log : ZMod (m+n)) := by
  have hd : (Q-C W).natDegree < n := (natDegree_sub_C (p := Q)) ▸ hQ
  have he0 : 0 < u (algebraMap K E (-(H^q))) := pos_iff_ne_zero.mpr (by simp [hH])
  have hval := root_value_pow_eq_of_single_side u (Q-C W).support
    (fun i => algebraMap K E ((Q-C W).coeff i)) (fun i => m+i) he0
    (fun i hi => Nat.add_lt_add_left ((le_natDegree_of_mem_supp i hi).trans_lt hd) m)
    (fun i hi => by
      rw [hbase, hbase, pow_right_comm (v _) _ (m+n), pow_right_comm (v _) _ (m+n-(m+i))]
      exact pow_lt_pow_left₀ (side_strict v hm hQ hprim hside hi) zero_le (by omega))
    (equation_of_ratio_root hy)
  rw [hbase, v.map_neg] at hval
  have hlog : (u y).log = (v (H^q)).log := congrArg WithZero.log <|
    (pow_left_inj₀ zero_le zero_le (by omega : m+n ≠ 0)).mp hval
  refine ⟨hlog, hlog ▸ (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact hprim

/-- The normalized ratio field of the ideal-endpoint chart has one boundary
place, residue degree one and ramification index m+n. -/
theorem eliminant_boundary {V : Type*} [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] {p : ℕ} [CharP K p]
    (v : HeightOneSpectrum V) {H W : K} {Q : K[X]} {m n q : ℕ}
    (hm : 0 < m) (hQ : Q.natDegree < n) (hH : H ≠ 0) (htame : ¬ p ∣ m+n)
    (hprim : (m+n).Coprime ((v.valuation K) (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q-C W).support, v.valuation K ((Q-C W).coeff j)^(m+n) ≤
      v.valuation K (H^q)^(n-j)) :
    let E := AdjoinRoot (eliminant H W Q m n q)
    Algebra.IsSeparable K E ∧ Module.finrank K E = m+n ∧
      ∃ P : v.asIdeal.primesOver (integralClosure V E),
        P.1.ramificationIdx V = m+n ∧ P.1.inertiaDeg V = 1 ∧
          ∀ P' : v.asIdeal.primesOver (integralClosure V E), P' = P := by
  let F := eliminant H W Q m n q
  let E := AdjoinRoot F
  have hirr : Irreducible F := irreducible_eliminant (v.valuation K) H W Q hm hQ hH hprim hside
  let : Fact (Irreducible F) := ⟨hirr⟩
  have hM : F.natDegree = m+n := degree_eliminant H W Q hQ
  have hmon : F.Monic := monic_eliminant H W Q hQ
  obtain ⟨hsep,hrank⟩ := adjoinRoot_separable_and_finrank F hmon
    (OrdinaryInfinity.separable_of_not_dvd_natDegree hirr (hM ▸ htame))
  let : Algebra.IsSeparable K E := hsep
  let : FiniteDimensional K E := hmon.finite_adjoinRoot
  let y : E := AdjoinRoot.root F
  have hy : aeval y F = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have he : 0 < v.valuation K (-(H^q)) := pos_iff_ne_zero.mpr (by simp [hH])
  have hc : (m+n).Coprime ((v.valuation K) (-(H^q))).log.natAbs := by
    simpa only [(v.valuation K).map_neg] using hprim
  have hd : (Q-C W).natDegree < n := (natDegree_sub_C (p := Q)) ▸ hQ
  refine ⟨hsep, hrank.trans hM, ?_⟩
  exact (normalization_place_of_single_side v (Q-C W).support (Q-C W).coeff (fun i => m+i) he hc
    (fun i hi => Nat.add_lt_add_left ((le_natDegree_of_mem_supp i hi).trans_lt hd) m)
    (fun _ hi => side_strict (v.valuation K) hm hQ hprim hside hi)
    (equation_of_ratio_root hy)).2 (hrank.trans hM).le

/-- The integral-closure prolongation on the actual ratio field supplies
both pole classes of the signed basis and the normalized ratio size. -/
theorem exists_eliminant_valuation {V : Type*} [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] {p : ℕ} [CharP K p]
    (v : HeightOneSpectrum V) {H W : K} {Q : K[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (hmeq : m = ℓ*q) (hQ : Q.natDegree < n) (hH : H ≠ 0)
    (htame : ¬ p ∣ m+n) (hprim : (m+n).Coprime ((v.valuation K) (H^q)).log.natAbs)
    (hside : ∀ j ∈ (Q-C W).support, v.valuation K ((Q-C W).coeff j)^(m+n) ≤
      v.valuation K (H^q)^(n-j)) :
    let F := eliminant H W Q m n q
    let E := AdjoinRoot F
    let y := AdjoinRoot.root F
    ∃ u : Valuation E ℤᵐ⁰, (∀ a : K, u (algebraMap K E a) = v.valuation K a ^ (m+n)) ∧
      (∀ a : K, ((u (algebraMap K E a)).log : ZMod (m+n)) = 0) ∧
      (u y).log = ((v.valuation K) (H^q)).log ∧ IsUnit ((u y).log : ZMod (m+n)) ∧
      ∀ scale : ℝ, (scale / ((m+n : ℕ) : ℝ)) * (u y).log =
        ((m : ℝ) / ((m+n : ℕ) : ℝ)) * (scale * ((v.valuation K) H).log / (ℓ : ℝ)) := by
  let F := eliminant H W Q m n q
  let E := AdjoinRoot F
  let T := ↥(integralClosure V E)
  let : Fact (Irreducible F) := ⟨irreducible_eliminant _ H W Q hm hQ hH hprim hside⟩
  let : FiniteDimensional K E := (monic_eliminant H W Q hQ (m := m) (q := q)).finite_adjoinRoot
  obtain ⟨hsep,_,P,he,_,_⟩ := eliminant_boundary v hm hQ hH htame hprim hside
  let : Algebra.IsSeparable K E := hsep
  let : IsDedekindDomain T := integralClosure.isDedekindDomain V K E
  let : IsFractionRing T E := IsIntegralClosure.isFractionRing_of_finite_extension V K E T
  let : Module.Finite V T := IsIntegralClosure.finite V K E T
  let : Module.IsTorsionFree V E := Module.IsTorsionFree.trans_faithfulSMul V K E
  let : Module.IsTorsionFree V T := IsIntegralClosure.isTorsionFree V E
  let w : HeightOneSpectrum T := ⟨P.1, P.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1⟩
  let : w.asIdeal.LiesOver v.asIdeal := P.property.2
  let u := w.valuation E
  have hbase : ∀ a : K, u (algebraMap K E a) = v.valuation K a ^ (m+n) :=
    OrdinaryBasisSize.valuation_restricts_of_ramificationIdx v w he
  have hroot : aeval (AdjoinRoot.root F) F = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨hlog,hu⟩ := ratio_log_of_total_ramification _ u hm hQ hH hprim hside hbase hroot
  refine ⟨u,hbase,?_,hlog,hu,?_⟩
  · intro a
    rw [hbase, WithZero.log_pow, Int.nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul]
  · intro scale
    rw [hlog, map_pow, WithZero.log_pow, Int.nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hℓ : ℓ ≠ 0 := fun hz => by simp [hz] at hmeq; omega
    have hM : (m+n : ℕ) ≠ 0 := by omega
    field_simp
    rw [hmeq, Nat.cast_mul]
    ring

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
