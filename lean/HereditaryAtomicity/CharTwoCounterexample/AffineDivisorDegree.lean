import HereditaryAtomicity.CharTwoCounterexample.OnePole
import HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Finite fibres of the zero divisor on a one-pole affine chart

The support of an affine function consists of the height-one primes containing
it. For a divisor of its pullback to a finite cover, every zero lies above
this finite set. The product formula computes the pole from the weighted
orders in those fibres.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.AffineDivisorDegree

noncomputable section

open FunctionField FunctionField.Chart IsDedekindDomain
open SmallDivisorDescent
open scoped Polynomial RatFunc BigOperators WithZero

open Polynomial

section AffineTower

variable (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k[X] K] [Algebra k[X] L] [Algebra k⟮X⟯ L]
    [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]

/-- Over a common polynomial line, every function-field embedding restricts
to a compatible finite faithful extension of the actual affine normalizations. -/
theorem affine_extension_of_embedding (σ : K →ₐ[k[X]] L) :
    letI : Algebra (ringOfIntegers k K) (ringOfIntegers k L) :=
      σ.mapIntegralClosure.toRingHom.toAlgebra
    IsScalarTower k[X] (ringOfIntegers k K) (ringOfIntegers k L) ∧
      FaithfulSMul (ringOfIntegers k K) (ringOfIntegers k L) ∧
      Module.Finite (ringOfIntegers k K) (ringOfIntegers k L) := by
  let ι : ringOfIntegers k K →ₐ[k[X]] ringOfIntegers k L := σ.mapIntegralClosure
  let : Algebra (ringOfIntegers k K) (ringOfIntegers k L) := ι.toRingHom.toAlgebra
  let ht : IsScalarTower k[X] (ringOfIntegers k K) (ringOfIntegers k L) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  refine ⟨ht, (faithfulSMul_iff_algebraMap_injective _ _).mpr ?_,
    @Module.Finite.of_restrictScalars_finite k[X] (ringOfIntegers k K)
      (ringOfIntegers k L) _ _ _ _ _ _ ht _⟩
  intro x y h
  exact Subtype.ext (σ.injective (congrArg (fun z : ringOfIntegers k L => (z : L)) h))

end AffineTower

section FinitePlaces

variable (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
    [Algebra k[X] L] [Algebra k⟮X⟯ L] [IsScalarTower k[X] k⟮X⟯ L]
    [FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    [Algebra (ringOfIntegers k K) (ringOfIntegers k L)]
    [IsScalarTower k[X] (ringOfIntegers k K) (ringOfIntegers k L)]

/-- Residue degrees multiply along every finite affine place of a tower over
the same constant field. -/
theorem finite_placeDegree_mul_inertiaDeg
    (P : HeightOneSpectrum (ringOfIntegers k K)) (Q : HeightOneSpectrum (ringOfIntegers k L))
    [Q.asIdeal.LiesOver P.asIdeal] :
    placeDegree k L (.inl Q) = placeDegree k K (.inl P) * Q.asIdeal.inertiaDeg (ringOfIntegers k K) := by
  have hbase : Q.asIdeal.under k[X] = P.asIdeal.under k[X] := by
    rw [Q.asIdeal.over_def P.asIdeal, Ideal.under_under]
  rw [placeDegree_finite_eq_base_mul_inertiaDeg, placeDegree_finite_eq_base_mul_inertiaDeg,
    hbase, Ideal.inertiaDeg_tower (R := k[X]) P.asIdeal Q.asIdeal, Nat.mul_assoc]

/-- Every point of the finite affine fibre has the expected degree over
the constant field, including all nonzero protected sheets. -/
theorem placeDegree_above
    [Module.Finite (ringOfIntegers k K) (ringOfIntegers k L)]
    [FaithfulSMul (ringOfIntegers k K) (ringOfIntegers k L)]
    (P : HeightOneSpectrum (ringOfIntegers k K))
    (Q : P.asIdeal.primesOver (ringOfIntegers k L)) :
    placeDegree k L (.inl (SmallDivisorDescent.above P Q)) =
      placeDegree k K (.inl P) * Q.val.inertiaDeg (ringOfIntegers k K) :=
  finite_placeDegree_mul_inertiaDeg k K L P (SmallDivisorDescent.above P Q)

end FinitePlaces

section ZeroSheet

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Reducing at a zero of the monogenic coordinate keeps only the constant
coefficient of every old-coefficient representative. -/
private theorem quotient_aeval_at_zero_sheet (Q : Ideal B) {t : B} (ht : t ∈ Q)
    (p : A[X]) : Ideal.Quotient.mk Q (aeval t p) =
      Ideal.Quotient.mk Q (algebraMap A B (p.coeff 0)) := by
  let f := IsScalarTower.toAlgHom A B (B ⧸ Q)
  have hzero : f t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  change f (aeval t p) = f (algebraMap A B (p.coeff 0))
  rw [← aeval_algHom_apply, hzero, f.commutes, ← coeff_zero_eq_aeval_zero']

/-- Two points above the same old point which kill the coordinate impose
the same membership test on every affine element. -/
theorem unique_zero_sheet (pb : PowerBasis A B) (P : HeightOneSpectrum A)
    (Q Q' : P.asIdeal.primesOver B)
    (hQ : algebraMap B Q.val.ResidueField pb.gen = 0)
    (hQ' : algebraMap B Q'.val.ResidueField pb.gen = 0) : Q = Q' := by
  apply Subtype.ext
  ext b
  obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' b
  have h (T : P.asIdeal.primesOver B) (hT : pb.gen ∈ T.val) :
      aeval pb.gen p ∈ T.val ↔ p.coeff 0 ∈ P.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, quotient_aeval_at_zero_sheet T.val hT p,
      Ideal.Quotient.eq_zero_iff_mem, ← T.val.mem_of_liesOver P.asIdeal]
  exact (h Q (Ideal.algebraMap_residueField_eq_zero.mp hQ)).trans
    (h Q' (Ideal.algebraMap_residueField_eq_zero.mp hQ')).symm

end ZeroSheet

section ResidueGenerator

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [Algebra A B] [Module.Finite A B]

/-- The residue of an affine power-basis generator generates the entire residue
extension at every closed lift, including ramified lifts. -/
theorem residue_generator_natDegree_eq_inertiaDeg (pb : PowerBasis A B)
    (P : HeightOneSpectrum A) (q : P.asIdeal.primesOver B) :
    letI := (Ideal.ResidueField.map P.asIdeal q.val (algebraMap A B) (q.val.over_def P.asIdeal)).toAlgebra
    (minpoly P.asIdeal.ResidueField (algebraMap B q.val.ResidueField pb.gen)).natDegree =
      q.val.inertiaDeg A := by
  let ρ := Ideal.ResidueField.map P.asIdeal q.val (algebraMap A B) (q.val.over_def P.asIdeal)
  let : Algebra P.asIdeal.ResidueField q.val.ResidueField := ρ.toAlgebra
  let : Algebra A q.val.ResidueField := ((algebraMap B q.val.ResidueField).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B q.val.ResidueField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower A P.asIdeal.ResidueField q.val.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun a => (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm)
  let t := algebraMap B q.val.ResidueField pb.gen
  change (minpoly P.asIdeal.ResidueField t).natDegree = q.val.inertiaDeg A
  have hdeg : q.val.inertiaDeg A = Module.finrank P.asIdeal.ResidueField q.val.ResidueField :=
    Ideal.inertiaDeg_eq_of_isFractionRing P.asIdeal q.val P.asIdeal.ResidueField q.val.ResidueField
  have : Module.Finite P.asIdeal.ResidueField q.val.ResidueField :=
    Module.finite_of_finrank_pos (hdeg ▸ Ideal.inertiaDeg_pos q.val A)
  have hgen : Algebra.adjoin P.asIdeal.ResidueField {t} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    intro y
    obtain ⟨b, rfl⟩ := q.val.algebraMap_residueField_surjective y
    obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' b
    refine ⟨f.map (algebraMap A P.asIdeal.ResidueField), ?_⟩
    change (f.map _).eval₂ ρ t = (algebraMap B q.val.ResidueField) (f.eval₂ (algebraMap A B) pb.gen)
    rw [eval₂_map, hom_eval₂]
    have hcomm : ρ.comp (algebraMap A P.asIdeal.ResidueField) =
        (algebraMap B q.val.ResidueField).comp (algebraMap A B) :=
      RingHom.ext fun a => Ideal.ResidueField.map_algebraMap _ _ _ _ a
    rw [hcomm]
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite P.asIdeal.ResidueField t) hgen
  exact (show b.dim = _ from PowerBasis.ofAdjoinEqTop_dim _ _).symm.trans (b.finrank.symm.trans hdeg.symm)

/-- A zero sheet of a monogenic affine cover has residue degree one. -/
theorem inertiaDeg_eq_one_of_generator_zero (pb : PowerBasis A B)
    (P : HeightOneSpectrum A) (q : P.asIdeal.primesOver B)
    (ht : algebraMap B q.val.ResidueField pb.gen = 0) : q.val.inertiaDeg A = 1 := by
  let := (Ideal.ResidueField.map P.asIdeal q.val (algebraMap A B) (q.val.over_def P.asIdeal)).toAlgebra
  simpa [ht] using (residue_generator_natDegree_eq_inertiaDeg pb P q).symm

end ResidueGenerator

section Regroup

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- Regrouping a finite divisor by contraction. Each closed point contributes
its order upstairs times its full degree over the constants. -/
theorem weighted_fibre_sum_eq_divisor_degree (s : Finset (HeightOneSpectrum A))
    (D : HeightOneSpectrum B →₀ ℤ) (wA : HeightOneSpectrum A → ℕ) (wB : HeightOneSpectrum B → ℕ)
    (hs : ∀ Q ∈ D.support, ∃ P ∈ s, Q.asIdeal.LiesOver P.asIdeal)
    (hw : ∀ P ∈ s, ∀ q : P.asIdeal.primesOver B,
      wB (SmallDivisorDescent.above P q) = wA P * q.val.inertiaDeg A) :
    ∑ P ∈ s, (wA P : ℤ) * ∑ q : P.asIdeal.primesOver B,
        (q.val.inertiaDeg A : ℤ) * D (SmallDivisorDescent.above P q) =
      D.sum (fun Q m => m * (wB Q : ℤ)) := by
  classical
  let fibre (P : HeightOneSpectrum A) : Finset (HeightOneSpectrum B) :=
    Finset.univ.image (SmallDivisorDescent.above P)
  let F (Q : HeightOneSpectrum B) := D Q * (wB Q : ℤ)
  have hfibre (P : HeightOneSpectrum A) (Q : HeightOneSpectrum B) :
      Q ∈ fibre P ↔ Q.asIdeal.LiesOver P.asIdeal := by
    constructor
    · intro h
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
      exact q.property.2
    · intro h
      let q : P.asIdeal.primesOver B := ⟨Q.asIdeal, Q.isPrime, h⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, HeightOneSpectrum.ext rfl⟩
  have hdisj : (s : Set (HeightOneSpectrum A)).PairwiseDisjoint fibre := by
    intro P _ P' _ hne
    apply Finset.disjoint_left.mpr
    intro Q hQ hQ'
    exact hne (HeightOneSpectrum.ext (((hfibre _ _).mp hQ).over.trans ((hfibre _ _).mp hQ').over.symm))
  have hsub : D.support ⊆ s.biUnion fibre := by
    intro Q hQ
    obtain ⟨P, hP, hQP⟩ := hs Q hQ
    exact Finset.mem_biUnion.mpr ⟨P, hP, (hfibre _ _).mpr hQP⟩
  calc
    _ = ∑ P ∈ s, ∑ Q ∈ fibre P, F Q := by
      apply Finset.sum_congr rfl
      intro P hP
      have hinj : Function.Injective (SmallDivisorDescent.above (B := B) P) :=
        fun x y h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
      simp only [Finset.mul_sum, fibre, Finset.sum_image (fun x _ y _ h => hinj h)]
      apply Finset.sum_congr rfl
      intro q _
      simp only [F, hw P hP q, Nat.cast_mul]
      ring
    _ = ∑ Q ∈ s.biUnion fibre, F Q := (Finset.sum_biUnion hdisj).symm
    _ = ∑ Q ∈ D.support, F Q := (Finset.sum_subset hsub (fun Q _ hQ => by
      simp [F, Finsupp.notMem_support_iff.mp hQ])).symm
    _ = _ := rfl

end Regroup

/-- Pullback multiplies the normalized order by the ramification index.
In particular an unramified fibre has exactly the order transported in
`SmallDivisorDescent.Protected`. -/
theorem ord_algebraMap {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    (P : HeightOneSpectrum A) (Q : HeightOneSpectrum B) [Q.asIdeal.LiesOver P.asIdeal] (x : A) :
    ord Q (algebraMap A B x) = (Q.asIdeal.ramificationIdx A : ℤ) * ord P x := by
  rw [ord, ← HeightOneSpectrum.intValuation_liesOver P Q x,
    Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal Q.asIdeal P.ne_bot,
    WithZero.log_pow, nsmul_eq_mul, ord, mul_neg]

/-- In a monogenic fibre only the unramifiedness and the lower bound on
the nonzero residue degrees need to be verified for protection. -/
theorem protected_of_residue_degrees {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
    (pb : PowerBasis A B) (P : HeightOneSpectrum A)
    (he : ∀ q : P.asIdeal.primesOver B, q.val.ramificationIdx A = 1)
    (hdegree : ∀ q : P.asIdeal.primesOver B, algebraMap B q.val.ResidueField pb.gen ≠ 0 →
      pb.dim - 1 ≤ q.val.inertiaDeg A) : Protected P pb.gen pb.dim where
  unramified q a _ := by
    rw [ord_algebraMap P (above P q), show (above P q).asIdeal.ramificationIdx A = 1 from he q,
      Nat.cast_one, one_mul]
  totalDegree := sum_inertiaDeg_of_unramified P pb he
  residueDegree q hq := (hdegree q hq).trans_eq (residue_generator_natDegree_eq_inertiaDeg pb P q).symm
  degreeAtZero := inertiaDeg_eq_one_of_generator_zero pb P
  uniqueZero := unique_zero_sheet pb P

variable (k K : Type*) [Field k] [Field K] [Algebra k⟮X⟯ K]
  [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The finite part of the principal divisor of a nonzero affine function. -/
def zeroDivisor (a : ringOfIntegers k K) (ha : a ≠ 0) :
    HeightOneSpectrum (ringOfIntegers k K) →₀ ℤ :=
  FractionalIdeal.principalDivisor (R := ringOfIntegers k K) (K := K)
    (Additive.ofMul (Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)))

/-- Its coefficients are the normalized orders of the affine ring. -/
theorem zeroDivisor_apply (a : ringOfIntegers k K) (ha : a ≠ 0)
    (P : HeightOneSpectrum (ringOfIntegers k K)) :
    zeroDivisor k K a ha P = ord P a := by
  let u := Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)
  have h := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul u) (.inl P)
  change P.valuation K (algebraMap _ K a) = _ at h
  rw [HeightOneSpectrum.valuation_of_algebraMap, principalDivisorA_apply_finite] at h
  simpa only [zeroDivisor, u, ord, WithZero.log_exp, neg_neg] using
    (congrArg (fun x : ℤᵐ⁰ => -WithZero.log x) h).symm

theorem zeroDivisor_nonneg (a : ringOfIntegers k K) (ha : a ≠ 0)
    (P : HeightOneSpectrum (ringOfIntegers k K)) : 0 ≤ zeroDivisor k K a ha P := by
  simpa only [zeroDivisor, principalDivisorA_apply_finite] using
    principalDivisorA_nonneg_at_finite_of_mem_ringOfIntegers k K ha P

/-- The initial multiplicity bound for the protected zero divisor of a
nonzero affine function. It is zero when the zero divisor is empty. -/
def maxZeroOrder (f : ringOfIntegers k K) (hf : f ≠ 0) : ℕ :=
  (zeroDivisor k K f hf).support.sup (fun P => (ord P f).toNat)

theorem ord_le_maxZeroOrder (f : ringOfIntegers k K) (hf : f ≠ 0)
    (P : HeightOneSpectrum (ringOfIntegers k K)) : ord P f ≤ maxZeroOrder k K f hf := by
  classical
  by_cases hP : P ∈ (zeroDivisor k K f hf).support
  · have h : (ord P f).toNat ≤ maxZeroOrder k K f hf :=
      Finset.le_sup (f := fun Q => (ord Q f).toNat) hP
    omega
  · rw [← zeroDivisor_apply k K f hf, Finsupp.notMem_support_iff.mp hP]
    exact Int.natCast_nonneg _

/-- Membership in the zero divisor is precisely reduction to zero. -/
theorem mem_zeroDivisor_support (a : ringOfIntegers k K) (ha : a ≠ 0)
    (P : HeightOneSpectrum (ringOfIntegers k K)) :
    P ∈ (zeroDivisor k K a ha).support ↔ a ∈ P.asIdeal := by
  classical
  rw [Finsupp.mem_support_iff, zeroDivisor_apply, ord, neg_ne_zero]
  rw [← not_iff_not, not_not, ← HeightOneSpectrum.intValuation_eq_one_iff]
  constructor
  · intro h
    simpa only [WithZero.exp_log (P.intValuation_ne_zero _ ha), WithZero.exp_zero]
      using congrArg WithZero.exp h
  · intro h
    simp [h]

/-- The total degree of the affine zero divisor equals the positive logarithm
of the valuation at the unique rational point at infinity. -/
theorem sum_zeroDivisor_eq_pole (I : OnePole.RationalInfinity k K)
    (a : ringOfIntegers k K) (ha : a ≠ 0) :
    (zeroDivisor k K a ha).sum (fun P m => m * (placeDegree k K (.inl P) : ℤ)) =
      WithZero.log (placeValuation k K (.inr I.point) (a : K)) := by
  let u := Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)
  change OnePole.finitePrincipalDegree k K u = _
  rw [OnePole.finitePrincipalDegree_eq_neg_order k K I u,
    OnePole.order_infty_eq_neg_normDegree k K I u, neg_neg]
  exact (OnePole.log_valuation_infty_eq_normDegree k K I u).symm

/-- Restricting the effective zero divisor to any finite set gives the
old-stage degree inequality in ordinary divisor descent. -/
theorem weighted_order_le_pole (I : OnePole.RationalInfinity k K)
    (s : Finset (HeightOneSpectrum (ringOfIntegers k K))) (a : ringOfIntegers k K)
    (ha : a ≠ 0) :
    weightedPlaceOrder s (fun P => placeDegree k K (.inl P)) (fun P => ord P a) ≤
      WithZero.log (placeValuation k K (.inr I.point) (a : K)) := by
  classical
  let D := zeroDivisor k K a ha
  let d := fun P => (placeDegree k K (.inl P) : ℤ)
  have hrestrict : ∑ P ∈ s ∩ D.support, D P * d P = ∑ P ∈ s, D P * d P :=
    Finset.sum_subset Finset.inter_subset_left fun P hP hmiss => by
      have h : P ∉ D.support := fun h => hmiss (Finset.mem_inter.mpr ⟨hP, h⟩)
      simp [Finsupp.notMem_support_iff.mp h]
  rw [← sum_zeroDivisor_eq_pole k K I a ha]
  change (∑ P ∈ s, d P * ord P a) ≤ ∑ P ∈ D.support, D P * d P
  simp_rw [← zeroDivisor_apply k K a ha, mul_comm (d _)]
  rw [← hrestrict]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun P _ _ => mul_nonneg (zeroDivisor_nonneg k K a ha P) (Int.natCast_nonneg _)

section Tower

variable (L : Type*) [Field L] [Algebra k⟮X⟯ L] [Algebra k[X] L]
  [IsScalarTower k[X] k⟮X⟯ L] [_root_.FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
  [Algebra (ringOfIntegers k K) (ringOfIntegers k L)]
  [Module.Finite (ringOfIntegers k K) (ringOfIntegers k L)]
  [FaithfulSMul (ringOfIntegers k K) (ringOfIntegers k L)]

omit [FaithfulSMul (ringOfIntegers k K) (ringOfIntegers k L)] in
/-- A zero of a divisor of an old function lies over a zero of that function. -/
theorem under_mem_zeroDivisor_support_of_dvd (f : ringOfIntegers k K) (hf : f ≠ 0)
    (x : ringOfIntegers k L) (hx : x ≠ 0)
    (hxf : x ∣ algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f)
    (Q : HeightOneSpectrum (ringOfIntegers k L)) (hQ : Q ∈ (zeroDivisor k L x hx).support) :
    Q.under (ringOfIntegers k K) ∈ (zeroDivisor k K f hf).support := by
  rw [mem_zeroDivisor_support] at hQ ⊢
  obtain ⟨c, hc⟩ := hxf
  change algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f ∈ Q.asIdeal
  exact hc ▸ Q.asIdeal.mul_mem_right c hQ

/-- A bound for the multiplicities of the old function persists in every
unramified fibre of its zero divisor. Other fibres have order zero. -/
theorem ord_pullback_le (f : ringOfIntegers k K) (hf : f ≠ 0) (R : ℕ)
    (hbound : ∀ P ∈ (zeroDivisor k K f hf).support, ord P f ≤ R)
    (htransport : ∀ P ∈ (zeroDivisor k K f hf).support,
      ∀ q : P.asIdeal.primesOver (ringOfIntegers k L),
        ord (above P q) (algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f) = ord P f)
    (Q : HeightOneSpectrum (ringOfIntegers k L)) :
    ord Q (algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f) ≤ R := by
  classical
  let P := Q.under (ringOfIntegers k K)
  let : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  by_cases hP : P ∈ (zeroDivisor k K f hf).support
  · exact (htransport P hP ⟨Q.asIdeal, Q.isPrime, inferInstance⟩).trans_le (hbound P hP)
  · rw [ord_algebraMap P Q, ← zeroDivisor_apply k K f hf, Finsupp.notMem_support_iff.mp hP, mul_zero]
    exact Int.natCast_nonneg _

variable [IsScalarTower k[X] (ringOfIntegers k K) (ringOfIntegers k L)]

/-- The full pole order of a divisor of a pullback is measured in the finite
fibres above the zeros of the old function. -/
theorem weighted_fibreOrder_eq_pole (J : OnePole.RationalInfinity k L)
    (f : ringOfIntegers k K) (hf : f ≠ 0)
    (s : Finset (HeightOneSpectrum (ringOfIntegers k K))) (hs : (zeroDivisor k K f hf).support ⊆ s)
    (x : ringOfIntegers k L) (hx : x ≠ 0)
    (hxf : x ∣ algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f) :
    weightedPlaceOrder s (fun P => placeDegree k K (.inl P)) (fun P => fibreOrder P x) =
      WithZero.log (placeValuation k L (.inr J.point) (x : L)) := by
  rw [← sum_zeroDivisor_eq_pole k L J x hx]
  unfold weightedPlaceOrder fibreOrder
  simp_rw [← zeroDivisor_apply k L x hx]
  apply weighted_fibre_sum_eq_divisor_degree
  · intro Q hQ
    exact ⟨Q.under (ringOfIntegers k K), hs (under_mem_zeroDivisor_support_of_dvd k K L f hf x hx hxf Q hQ),
      ⟨rfl⟩⟩
  · exact fun P _ q => placeDegree_above k K L P q

variable [Algebra K L] [IsScalarTower k⟮X⟯ K L] [FiniteDimensional K L]
  [Algebra (ringOfIntegers k K) L]
  [hAKL : @IsScalarTower (ringOfIntegers k K) K L
    (inferInstance : (Algebra (ringOfIntegers k K) K)).toSMul
    (inferInstance : (Algebra K L)).toSMul (inferInstance : (Algebra (ringOfIntegers k K) L)).toSMul]
  [hABL : @IsScalarTower (ringOfIntegers k K) (ringOfIntegers k L) L
    (inferInstance : (Algebra (ringOfIntegers k K) (ringOfIntegers k L))).toSMul
    (inferInstance : (Algebra (ringOfIntegers k L) L)).toSMul
    (inferInstance : (Algebra (ringOfIntegers k K) L)).toSMul]

omit [Module.Finite (ringOfIntegers k K) (ringOfIntegers k L)]
  [FaithfulSMul (ringOfIntegers k K) (ringOfIntegers k L)]
  [IsScalarTower k[X] (ringOfIntegers k K) (ringOfIntegers k L)] in
/-- On old functions the two integer pole orders differ by the dimension
of the power basis of the ordinary cover. -/
theorem pole_pullback (I : OnePole.RationalInfinity k K) (J : OnePole.RationalInfinity k L)
    (pb : PowerBasis (ringOfIntegers k K) (ringOfIntegers k L))
    (a : ringOfIntegers k K) (ha : a ≠ 0) :
    WithZero.log (placeValuation k L (.inr J.point)
        (algebraMap (ringOfIntegers k L) L (algebraMap (ringOfIntegers k K) (ringOfIntegers k L) a))) =
      WithZero.log (placeValuation k K (.inr I.point) (a : K)) * pb.dim := by
  let u := Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)
  let v := Units.map (algebraMap K L).toMonoidHom u
  have he := OnePole.log_valuation_infty_eq_normDegree k L J v
  change WithZero.log (placeValuation k L _ (algebraMap K L (a : K))) =
    (Algebra.norm k⟮X⟯ (algebraMap K L (a : K))).intDegree at he
  have hdim : Module.finrank K L = Module.finrank (ringOfIntegers k K) (ringOfIntegers k L) :=
    IsFractionRing.finrank_eq (ringOfIntegers k K) K (ringOfIntegers k L) L
  rw [OnePole.intDegree_norm_algebraMap k K L, hdim, pb.finrank] at he
  rw [← IsScalarTower.algebraMap_apply (ringOfIntegers k K) (ringOfIntegers k L) L,
    IsScalarTower.algebraMap_apply (ringOfIntegers k K) K L]
  change WithZero.log (placeValuation k L (.inr J.point) (algebraMap K L (a : K))) = _
  rw [he, mul_comm]
  exact congrArg (fun d : ℤ => d * pb.dim) (OnePole.log_valuation_infty_eq_normDegree k K I u).symm

/-- Ordinary divisor descent specialized to the actual affine normalizations.
The only finite places to protect are the zeros of the old function. -/
theorem ordinary_descent (I : OnePole.RationalInfinity k K) (J : OnePole.RationalInfinity k L)
    (pb : PowerBasis (ringOfIntegers k K) (ringOfIntegers k L))
    (f : ringOfIntegers k K) (hf : f ≠ 0) (R : ℕ) (hRM : R < pb.dim)
    (ht : pb.gen ≠ 0) (htunit : ¬ IsUnit pb.gen)
    (hpole : 0 < WithZero.log (placeValuation k L (.inr J.point) (pb.gen : L)))
    (hcoprime : IsUnit ((WithZero.log (placeValuation k L (.inr J.point) (pb.gen : L)) : ℤ) : ZMod pb.dim))
    (hprotect : ∀ P ∈ (zeroDivisor k K f hf).support, Protected P pb.gen pb.dim)
    (hbound : ∀ P ∈ (zeroDivisor k K f hf).support, ord P f ≤ R)
    (g : ringOfIntegers k L) (hg : g ∣ algebraMap (ringOfIntegers k K) (ringOfIntegers k L) f)
    (hcut : WithZero.log (placeValuation k L (.inr J.point) (g : L)) <
      ((pb.dim - 1 : ℕ) : ℤ) * WithZero.log (placeValuation k L (.inr J.point) (pb.gen : L))) :
    ∃ (b : ringOfIntegers k K) (a : ℕ), b ∣ f ∧ a ≤ R ∧
      g = algebraMap (ringOfIntegers k K) (ringOfIntegers k L) b * pb.gen ^ a := by
  let s := (zeroDivisor k K f hf).support
  apply ordinary_divisor_descent pb (placeValuation k L (.inr J.point))
    (fun z => WithZero.log (placeValuation k K (.inr I.point) (z : K)))
    s (fun P => placeDegree k K (.inl P)) f hf R hRM (pole_pullback k K L I J pb)
    _ ht htunit hpole hcoprime hprotect _ (weighted_order_le_pole k K I s)
    (weighted_fibreOrder_eq_pole k K L J f hf s Finset.Subset.rfl) g hg hcut
  · intro z hz
    simpa only [weightedPlaceOrder, Finset.sum_empty] using
      weighted_order_le_pole k K I ∅ z hz
  · exact ord_pullback_le k K L f hf R hbound
      (fun P hP q => (hprotect P hP).unramified q f hf)

end Tower

end

end HereditaryAtomicity.CharTwoCounterexample.AffineDivisorDegree
