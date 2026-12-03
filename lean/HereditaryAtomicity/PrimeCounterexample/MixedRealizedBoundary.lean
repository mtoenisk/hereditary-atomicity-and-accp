import HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The mixed boundary in the fraction field of a realized stage

The normalization is taken in the specified upper field. The unique
place found there determines the valuations of the actual coordinates.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

open scoped Polynomial WithZero
open Polynomial OrdinaryPresentation IsDedekindDomain

/-- A finite ordinary stage of prime tame total degree gives a separable
extension of its old fraction field, for any compatible fraction fields. -/
theorem fraction_separable_and_degree {p : ℕ} (hp : p.Prime)
    {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [CharP K p] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    {d : ℕ} (h : Module.finrank A B = d) (hprime : d.Prime) (hne : p ≠ d) :
    Module.finrank K L = d ∧ Algebra.IsSeparable K L := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : Module.finrank K L = d := (IsFractionRing.finrank_eq A K B L).trans h
  refine ⟨hd,?_⟩
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hd ▸ hprime.pos)
  apply (isSeparable_iff_finInsepDegree_eq_one K L).mpr
  obtain ⟨r, hr⟩ := finInsepDegree_eq_pow K L p
  cases r with
  | zero => simpa using hr
  | succ r =>
    have hdiv : p ∣ d := ⟨Field.finSepDegree K L * p ^ r, by
      rw [← hd, ← Field.finSepDegree_mul_finInsepDegree K L, hr, pow_succ]; ring⟩
    exact ((Nat.dvd_prime hprime).mp hdiv |>.elim hp.ne_one hne).elim

open CharTwoCounterexample OrdinaryInfinity in
/-- A root of the actual eliminant in a field of the bounded degree determines a
unique totally ramified branch over the given old place. -/
theorem full_branch_of_root {V K E : Type*} [CommRing V] [IsDedekindDomain V] [Field K] [Field E]
    [Algebra V K] [IsFractionRing V K] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] (P : HeightOneSpectrum V)
    {e w : K} {G : K[X]} {m n : ℕ} (hm : 0 < m) (hG : G.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime ((P.valuation K) (e^m)).log.natAbs) (hside : CoefficientSide (P.valuation K) e w G m n)
    {t : E} (ht : aeval t (ratioEliminant e w G m n) = 0) (hd : Module.finrank K E ≤ m+n) :
    ∃ r : P.asIdeal.primesOver (integralClosure V E), r.val.ramificationIdx V = m+n ∧
      r.val.inertiaDeg V = 1 ∧ ∀ q : P.asIdeal.primesOver (integralClosure V E), q = r := by
  let v := P.valuation K
  have hg : (G-C w).natDegree < n := (natDegree_sub_C (p := G)) ▸ hG
  have hp : 0 < v (-(e^m)) := pos_iff_ne_zero.mpr (by simp [he])
  have hc : (m+n).Coprime (v (-(e^m))).log.natAbs := by simpa [v] using hcop
  refine (OrdinaryCover.normalization_place_of_single_side P (G-C w).support (G-C w).coeff (fun b => m+b)
    hp hc (fun b hb => Nat.add_lt_add_left ((le_natDegree_of_mem_supp b hb).trans_lt hg) m) ?_ (root_equation ht)).2 hd
  intro b hb
  have hbn := (le_natDegree_of_mem_supp b hb).trans_lt hg
  rw [v.map_neg]
  apply strict_interior_of_primitive_side (by omega) (by omega) hcop
  simpa only [show m+n-(m+b) = n-b by omega] using hside b hb

/-- The chosen coordinate pair in the realized upper field determines a
unique prime of the old place's normalization. In its discrete units the
old poles are multiplied by the total degree, and the endpoint and ratio
acquire their exact poles and primitive signed-basis classes. -/
theorem exists_realized_boundary {A ι k K L V : Type*} [CommRing A] [Nontrivial A] [Fintype ι] [Field k]
    [Algebra k A] [Field K] [Algebra A K] [FaithfulSMul A K] [Field L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] [Algebra V L] [IsScalarTower V K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (D : Data A ι) {p : ℕ} (ha : D.Admissible p) (v : HeightOneSpectrum V)
    (hb : D.Boundary (k := k) (K := K) v) (c : Fin 4 → k) (x y : L)
    (hxy : x*y = algebraMap A L D.e)
    (hrel : x^D.m+y^D.n+(D.tail c).aeval y = algebraMap A L (D.b^D.N))
    (hd : Module.finrank K L = D.m+D.n) :
    let W := ↥(integralClosure V L)
    letI : IsDedekindDomain W := integralClosure.isDedekindDomain V K L
    letI : IsFractionRing W L := IsIntegralClosure.isFractionRing_of_finite_extension V K L W
    ∃ q : HeightOneSpectrum W, q.asIdeal.LiesOver v.asIdeal ∧
      q.asIdeal.ramificationIdx V = D.m+D.n ∧ q.asIdeal.inertiaDeg V = 1 ∧
      (∀ r : v.asIdeal.primesOver W, r.1 = q.asIdeal) ∧
      (∀ a : K, q.valuation L (algebraMap K L a) = v.valuation K a ^ (D.m+D.n)) ∧
      OrdinaryBasisSize.PoleClasses (A := A) (q.valuation L) x y D.m D.n ∧
      (q.valuation L x).log = D.n * (v.valuation K (algebraMap A K D.e)).log ∧
      (q.valuation L y).log = D.m * (v.valuation K (algebraMap A K D.e)).log := by
  dsimp only
  let W := ↥(integralClosure V L)
  let : IsDedekindDomain W := integralClosure.isDedekindDomain V K L
  let : IsFractionRing W L := IsIntegralClosure.isFractionRing_of_finite_extension V K L W
  let : Module.Finite V W := IsIntegralClosure.finite V K L W
  let : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V K L
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V L
  let u := v.valuation K
  let e := algebraMap A K D.e
  let w := algebraMap A K (D.b^D.N)
  let F := (D.tail c).map (algebraMap A K)
  have hF : F.natDegree < D.n := natDegree_map_le.trans_lt
    (MixedIncidence.taggedTail_natDegree_lt D.tag D.slot c ha.six_lt ha.slot_lt)
  have he : e ≠ 0 := by
    intro h
    have hh := hb.pole_pos
    change 0 < (u e).log at hh
    simp [h] at hh
  have hcop := OrdinaryInfinity.coprime_constant_pole_of_prime u ha.prime ha.m_pos
    (Int.natAbs_pos.mpr hb.pole_pos.ne') hb.pole_bound
  have txy : x*y = algebraMap K L e := by
    simpa only [e, ← IsScalarTower.algebraMap_apply A K L] using hxy
  have trel : x^D.m+y^D.n+F.aeval y = algebraMap K L w := by
    simpa only [F,w,aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply A K L] using hrel
  have ht := aeval_ratioEliminant e w F txy trel
  obtain ⟨r,hr,hi,hu⟩ := full_branch_of_root v ha.m_pos hF he hcop (hb.side c) ht hd.le
  let q : HeightOneSpectrum W :=
    ⟨r.1,r.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot r.1⟩
  let : q.asIdeal.LiesOver v.asIdeal := r.property.2
  have hbase := OrdinaryBasisSize.valuation_restricts_of_ramificationIdx (K := K) (L := L) v q hr
  have hclasses := OrdinaryBasisSize.poleClasses_of_ramification (A := A) u (q.valuation L)
    ha.prime hbase ha.m_pos hF he hcop (hb.side c) txy trel
  obtain ⟨hy,hx⟩ := OrdinaryInfinity.coordinate_values u (q.valuation L) ha.prime.pos hbase
    ha.m_pos hF he hcop (hb.side c) txy trel
  have hlog (z : L) (a : ℕ) (hz : q.valuation L z ^ (D.m+D.n) =
      q.valuation L (algebraMap K L e) ^ a) :
      (q.valuation L z).log = a*(u e).log := by
    rw [hbase,pow_right_comm] at hz
    have hl := congrArg WithZero.log hz
    simp only [WithZero.log_pow,Int.nsmul_eq_mul] at hl
    exact mul_left_cancel₀ (show ((D.m+D.n : ℕ) : ℤ) ≠ 0 by exact_mod_cast ha.prime.ne_zero) hl
  exact ⟨q,inferInstance,hr,hi,fun r' => congrArg Subtype.val (hu r'),hbase,hclasses,
    hlog _ _ hx,hlog _ _ hy⟩

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data
