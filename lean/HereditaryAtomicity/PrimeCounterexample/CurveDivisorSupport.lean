import HereditaryAtomicity.PrimeCounterexample.LateOrdinaryDescent

/-!
# Common affine divisor support for an ordinary curve step

The degree of the polynomial norm is the sum of the finite orders on any
affine normal model, weighted by the arithmetic degrees of the closed points.
The zeros of one old dividend suffice for every divisor upstairs, by applying
the relative norm. Restriction to these same points gives the coefficient
inequality for arbitrary old coefficients.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveDivisorSupport

open Polynomial IsDedekindDomain FunctionField FunctionField.Chart UniqueFactorizationMonoid
open CharTwoCounterexample CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial RatFunc WithZero nonZeroDivisors

noncomputable section
attribute [local instance] FractionRing.liftAlgebra

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- All closed zeros of a nonzero affine function. -/
def zeros (f : A) (hf : f ≠ 0) : Finset (HeightOneSpectrum A) := by
  have hs : {P : HeightOneSpectrum A | f ∈ P.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {f}) (by simpa using hf)).subset fun P hP =>
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hP)
  exact hs.toFinset

@[simp] theorem mem_zeros (f : A) (hf : f ≠ 0) (P : HeightOneSpectrum A) :
    P ∈ zeros f hf ↔ f ∈ P.asIdeal := Set.Finite.mem_toFinset _

section Curve

variable (k : Type*) [Field k] [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]
    [Algebra.IsSeparable (FractionRing k[X]) (FractionRing A)]

/-- The closed-point degree, as residue degree over the underlying polynomial prime. -/
def degree (P : HeightOneSpectrum A) : ℕ :=
  P.asIdeal.inertiaDeg k[X] * Module.finrank k (k[X] ⧸ P.asIdeal.under k[X])

omit [Algebra.IsSeparable (FractionRing k[X]) (FractionRing A)] [FaithfulSMul k[X] A] in
/-- The arithmetic weight equals the closed point's residue dimension over the constants. -/
theorem degree_eq_finrank [Algebra k A] [IsScalarTower k k[X] A] (P : HeightOneSpectrum A) :
    degree k P = Module.finrank k (A ⧸ P.asIdeal) := by
  let q := P.asIdeal.under k[X]
  let : q.IsMaximal := Ideal.IsMaximal.under k[X] P.asIdeal
  let : P.asIdeal.LiesOver q := ⟨rfl⟩
  let : Field (k[X] ⧸ q) := Ideal.Quotient.field q
  let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let : Algebra (k[X] ⧸ q) (A ⧸ P.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap (P.asIdeal.over_def q).ge
  let : FiniteDimensional k (k[X] ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let : FiniteDimensional (k[X] ⧸ q) (A ⧸ P.asIdeal) := by
    have h := Ideal.inertiaDeg_pos P.asIdeal k[X]
    rw [Ideal.inertiaDeg_eq_of_isMaximal q P.asIdeal] at h
    exact FiniteDimensional.of_finrank_pos h
  let : IsScalarTower k (k[X] ⧸ q) (A ⧸ P.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change Ideal.Quotient.mk _ (algebraMap k A x) = _
      rw [IsScalarTower.algebraMap_apply k k[X] A]
      rfl
  rw [degree, Ideal.inertiaDeg_eq_of_isMaximal q P.asIdeal, mul_comm]
  exact Module.finrank_mul_finrank k (k[X] ⧸ q) (A ⧸ P.asIdeal)

/-- On its own zero set the weighted affine order is exactly the polynomial norm degree. -/
theorem weighted_zeros_eq_norm_degree (a : A) (ha : a ≠ 0) :
    weightedPlaceOrder (zeros a ha) (degree k) (fun P => ord P a) =
      ((Algebra.intNorm k[X] A a).natDegree : ℤ) := by
  classical
  let factors := normalizedFactors (Ideal.span {a} : Ideal A)
  let W (J : Ideal A) := J.inertiaDeg k[X] * Module.finrank k (k[X] ⧸ J.under k[X])
  have hI : (Ideal.span {a} : Ideal A) ≠ ⊥ := by simpa using ha
  have hnorm := Ideal.sum_normalizedFactors_relNorm_of_isSeparable (Ideal.span {a}) hI
    (fun J : Ideal k[X] => Module.finrank k (k[X] ⧸ J))
  rw [Ideal.relNorm_singleton, polynomial_factorDegree_span k _ (Algebra.intNorm_ne_zero.mpr ha)] at hnorm
  have hsum : (Algebra.intNorm k[X] A a).natDegree = ∑ J ∈ factors.toFinset, factors.count J * W J := by
    simpa only [Finset.sum_multiset_map_count, nsmul_eq_mul, Nat.cast_id, factors, W] using hnorm
  have heq : (zeros a ha).image HeightOneSpectrum.asIdeal = factors.toFinset := by
    ext J
    rw [Finset.mem_image, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hI]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr ((mem_zeros ..).mp hP)⟩
    · rintro ⟨hP, hle⟩
      have hne : J ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hle))
      exact ⟨⟨J,hP,hne⟩, (mem_zeros ..).mpr ((Ideal.span_singleton_le_iff_mem J).mp hle), rfl⟩
  rw [hsum, ← heq, Finset.sum_image (fun _ _ _ _ h => HeightOneSpectrum.ext h), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro P _
  have hcount : ord P a = factors.count P.asIdeal := by
    rw [ord, P.intValuation_if_neg ha, WithZero.log_exp, neg_neg,
      Ideal.count_associates_factors_eq hI P.isPrime P.ne_bot]
  change (degree k P : ℤ) * ord P a = _
  rw [hcount, Nat.cast_mul, mul_comm]
  rfl

/-- Any finite coefficient test sees at most the absolute norm degree. -/
theorem weighted_le_norm_degree (s : Finset (HeightOneSpectrum A)) (a : A) (ha : a ≠ 0) :
    weightedPlaceOrder s (degree k) (fun P => ord P a) ≤ ((Algebra.intNorm k[X] A a).natDegree : ℤ) := by
  classical
  rw [← weighted_zeros_eq_norm_degree k a ha]
  let F (P : HeightOneSpectrum A) := (degree k P : ℤ) * ord P a
  have hrest : (s ∩ zeros a ha).sum F = s.sum F := Finset.sum_subset Finset.inter_subset_left
    fun P hP hn => by
      have hmiss : a ∉ P.asIdeal := fun h => hn (Finset.mem_inter.mpr ⟨hP, (mem_zeros ..).mpr h⟩)
      simp [ord, HeightOneSpectrum.intValuation_eq_one_iff.mpr hmiss]
  change s.sum F ≤ (zeros a ha).sum F
  rw [← hrest]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro P _ _
  apply mul_nonneg (Int.natCast_nonneg _)
  have h := (WithZero.log_le_log (P.intValuation_ne_zero _ ha) one_ne_zero).mpr (P.intValuation_le_one a)
  simpa [ord] using h

/-- All the zeros of a factor of a power of a fixed dividend occur among the latter's zeros. -/
theorem weighted_eq_norm_degree_of_dvd_pow {f a : A} (hf : f ≠ 0) (ha : a ≠ 0)
    {N : ℕ} (hd : a ∣ f ^ N) :
    weightedPlaceOrder (zeros f hf) (degree k) (fun P => ord P a) =
      ((Algebra.intNorm k[X] A a).natDegree : ℤ) := by
  classical
  rw [← weighted_zeros_eq_norm_degree k a ha]
  symm
  apply Finset.sum_subset
  · intro P hP
    exact (mem_zeros ..).mpr (P.isPrime.mem_of_pow_mem N (P.asIdeal.mem_of_dvd hd ((mem_zeros ..).mp hP)))
  · intro P _ hP
    simp [ord, HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (mem_zeros ..).mpr hP)]

end Curve

/-- A relative norm carries divisibility upstairs to divisibility by a fixed power
of the same dividend downstairs. The weighted transport works on any index type. -/
theorem weighted_relative_norm_of_dvd {A B ι : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A B] [Module.Finite A B] [Module.Free A B] [FaithfulSMul A B]
    (s : Finset ι) (d : ι → ℕ) (o : ι → A → ℤ) (o' : ι → B → ℤ)
    (size : A → ℤ) (f : A)
    (hold : ∀ a : A, a ≠ 0 → a ∣ f ^ Module.finrank A B →
      weightedPlaceOrder s d (fun i => o i a) = size a)
    (hnorm : ∀ i ∈ s, ∀ z : B, z ≠ 0 → o' i z = o i (Algebra.intNorm A B z))
    {z : B} (hz : z ≠ 0) (hd : z ∣ algebraMap A B f) :
    weightedPlaceOrder s d (fun i => o' i z) = size (Algebra.intNorm A B z) := by
  have hn := map_dvd (Algebra.intNorm A B) hd
  rw [Algebra.intNorm_eq_norm, Algebra.norm_algebraMap] at hn
  apply Eq.trans _ (hold _ (Algebra.intNorm_ne_zero.mpr hz) (Algebra.intNorm_eq_norm (A := A) (B := B) ▸ hn))
  exact Finset.sum_congr rfl fun i hi => congrArg ((d i : ℤ) * ·) (hnorm i hi z hz)

section Tower
variable (k : Type*) [Field k] [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]
    [Algebra.IsSeparable (FractionRing k[X]) (FractionRing A)]
variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B] [Algebra k[X] B]
    [IsScalarTower k[X] A B] [Module.Finite A B] [Module.Free A B] [FaithfulSMul A B]
    [Module.Finite k[X] B] [FaithfulSMul k[X] B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- Exact upper fibre sum for every divisor of the old dividend, on the old dividend's zeros. -/
theorem weighted_fibre_eq_norm_degree {f : A} (hf : f ≠ 0) (z : B) (hz : z ≠ 0)
    (hd : z ∣ algebraMap A B f) :
    weightedPlaceOrder (zeros f hf) (degree k) (fun P => fibreOrder P z) =
      ((Algebra.intNorm k[X] B z).natDegree : ℤ) := by
  rw [← Algebra.intNorm_intNorm (A := k[X]) (B := A) z]
  exact weighted_relative_norm_of_dvd (zeros f hf) (degree k) ord fibreOrder
    (fun a : A => ((Algebra.intNorm k[X] A a).natDegree : ℤ)) f
    (fun _ ha h => weighted_eq_norm_degree_of_dvd_pow k hf ha h)
    (fun P _ x hx => (OrdinaryNormExcess.ord_intNorm_eq_fibreOrder P x hx).symm) hz hd

omit [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing k[X]) (FractionRing A)] [FaithfulSMul A B] in
/-- The polynomial norm of a pulled-back function has degree multiplied by the cover rank. -/
theorem norm_degree_pullback (a : A) :
    ((Algebra.intNorm k[X] B (algebraMap A B a)).natDegree : ℤ) =
      (Module.finrank A B : ℤ) * ((Algebra.intNorm k[X] A a).natDegree : ℤ) := by
  rw [← Algebra.intNorm_intNorm (A := k[X]) (B := A), Algebra.intNorm_eq_norm (A := A) (B := B),
    Algebra.norm_algebraMap, map_pow, Polynomial.natDegree_pow, Nat.cast_mul]

end Tower

section Infinity
variable (k : Type*) [Field k] {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra k[X] B] [Module.Finite k[X] B] [FaithfulSMul k[X] B]
    [Algebra k[X] L] [Algebra k⟮X⟯ L] [IsScalarTower k[X] k⟮X⟯ L]
    [_root_.FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower k[X] B L]

/-- The polynomial norm degree measures the actual infinity pole on any finite normal model. -/
theorem norm_degree_eq_pole (I : OnePole.RationalInfinity k L) (z : B) (hz : z ≠ 0) :
    ((Algebra.intNorm k[X] B z).natDegree : ℤ) =
      (placeValuation k L (.inr I.point) (algebraMap B L z)).log := by
  let := IsIntegralClosure.of_isIntegrallyClosed B k[X] L
  let u := Units.mk0 (algebraMap B L z) ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hz)
  have h := OnePole.log_valuation_infty_eq_normDegree k L I u
  change _ = (Algebra.norm k⟮X⟯ (algebraMap B L z)).intDegree at h
  rw [← Algebra.algebraMap_intNorm (A := k[X]) (K := k⟮X⟯) (B := B) (L := L)] at h
  simpa [u] using h.symm

omit [Module.Finite k[X] B] in
/-- The actual function field chart supplies separability for the integral norm on any
finite normal affine model of its fraction field. -/
theorem separable_fraction_model (L : Type*) [Field L] [Algebra k[X] L] [Algebra k⟮X⟯ L]
    [IsScalarTower k[X] k⟮X⟯ L] [Algebra.IsSeparable k⟮X⟯ L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower k[X] B L] :
    Algebra.IsSeparable (FractionRing k[X]) (FractionRing B) := by
  refine Algebra.IsSeparable.of_equiv_equiv
    (FractionRing.algEquiv k[X] k⟮X⟯).symm.toRingEquiv
    (FractionRing.algEquiv B L).symm.toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes
    (FractionRing.algEquiv k[X] k⟮X⟯).symm (FractionRing.algEquiv B L).symm x

end Infinity

section CommonSupport

variable (k : Type*) [Field k] [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]
    {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra A B] [Algebra k[X] B] [IsScalarTower k[X] A B]
    [Module.Finite A B] [Module.Free A B] [FaithfulSMul A B]
    [Algebra k[X] L] [Algebra k⟮X⟯ L] [IsScalarTower k[X] k⟮X⟯ L]
    [_root_.FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower k[X] B L]

/-- On a finite free cover with one rational infinity, the old coefficient bound
and the exact upper divisor formula use the same old affine places and weights. -/
theorem common_support_at_infinity (I : OnePole.RationalInfinity k L) (f : A) (hf : f ≠ 0) :
    let v := (placeValuation k L (.inr I.point)).comap (algebraMap B L)
    (∀ a : A, a ≠ 0 → (Module.finrank A B : ℤ) *
      weightedPlaceOrder (zeros f hf) (degree k) (fun P => ord P a) ≤ (v (algebraMap A B a)).log) ∧
    (∀ z : B, z ≠ 0 → z ∣ algebraMap A B f →
      weightedPlaceOrder (zeros f hf) (degree k) (fun P => fibreOrder P z) = (v z).log) := by
  intro v
  let : Module.Finite k[X] B := Module.Finite.trans A B
  let : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (by rw [IsScalarTower.algebraMap_eq k[X] A B]; exact
      (FaithfulSMul.algebraMap_injective A B).comp (FaithfulSMul.algebraMap_injective k[X] A))
  let : Algebra.IsSeparable (FractionRing k[X]) (FractionRing B) := separable_fraction_model (B := B) k L
  let : Algebra.IsSeparable (FractionRing k[X]) (FractionRing A) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing k[X]) (FractionRing A) (FractionRing B)
  let : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing k[X]) (FractionRing A) (FractionRing B)
  constructor
  · intro a ha
    have hk := norm_degree_eq_pole k I (algebraMap A B a)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha)
    exact (mul_le_mul_of_nonneg_left (weighted_le_norm_degree k _ a ha) (Int.natCast_nonneg _)).trans_eq
      ((norm_degree_pullback k (B := B) a).symm.trans hk)
  · intro z hz hd
    exact (weighted_fibre_eq_norm_degree k hf z hz hd).trans (norm_degree_eq_pole k I z hz)

end CommonSupport

section Ordinary

open OrdinaryPresentation OrdinaryBasisSize

variable (k : Type*) [Field k] [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]

/-- Small-divisor descent on the actual ordinary presentation of a one-rational-infinity
affine curve. Only reducedness and the old multiplicity bound at the old dividend's
actual zeros are needed from the finite places. -/
theorem ordinary_descent (e w : A) (F : A[X]) {m n R : ℕ}
    (hm : 0 < m) (he : e ≠ 0) (hunit : ¬ IsUnit e) (hF : F.natDegree < n)
    [IsDedekindDomain (Ring e w F m n)]
    {L : Type*} [Field L] [Algebra k[X] L] [Algebra k⟮X⟯ L] [IsScalarTower k[X] k⟮X⟯ L]
    [_root_.FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    [Algebra (Ring e w F m n) L] [IsFractionRing (Ring e w F m n) L]
    [IsScalarTower k[X] (Ring e w F m n) L]
    (I : OnePole.RationalInfinity k L) :
    let v := (placeValuation k L (.inr I.point)).comap (algebraMap (Ring e w F m n) L)
    ∀ (_ : PoleClasses (A := A) v (endpoint e w F m n) (ratio e w F m n) m n)
    (_ : ((m+n : ℕ) : ℝ) * (v (ratio e w F m n)).log =
      (m : ℝ) * (v (algebraMap A _ e)).log)
    {f : A} (_ : f ≠ 0) {g : Ring e w F m n} (_ : g ∣ algebraMap A _ f)
    (_ : (v g).log < (v (endpoint e w F m n)).log)
    (_ : 2*m*R ≤ m+n)
    (_ : (2 : ℝ) * (v (algebraMap A _ f)).log < m * ((v (algebraMap A _ e)).log : ℝ))
    (_ : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal →
      (P.asIdeal.map (algebraMap A (Ring e w F m n))).IsRadical)
    (_ : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → ord P f ≤ R),
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = (ratio e w F m n)^a * algebraMap A _ b := by
  classical
  intro v boundary hratio f hf g hg hcut hM hgrowth hred hR
  let B := Ring e w F m n
  let base := signedBasis e w F he hm hF
  let : Module.Finite A B := Module.Finite.of_basis base
  let : Module.Free A B := Module.Free.of_basis base
  let : Module.Finite k[X] B := Module.Finite.trans A B
  let : FaithfulSMul k[X] B := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (by rw [IsScalarTower.algebraMap_eq k[X] A B]; exact
      (FaithfulSMul.algebraMap_injective A B).comp (FaithfulSMul.algebraMap_injective k[X] A))
  have dim : Module.finrank A B = m+n := by
    rw [Module.finrank_eq_card_basis base, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have pole (z : B) (hz : z ≠ 0) : ((Algebra.intNorm k[X] B z).natDegree : ℤ) = (v z).log := by
    exact norm_degree_eq_pole k I z hz
  obtain ⟨hold,hnew⟩ := common_support_at_infinity (B := B) k I f hf
  have hx : 0 ≤ (v (endpoint e w F m n)).log := by
    have hx0 : endpoint e w F m n ≠ 0 := fun h => boundary.x_ne (by rw [h, map_zero])
    rw [← pole _ hx0]
    exact Int.natCast_nonneg _
  refine LateOrdinaryDescent.ordinary_descent e w F hm he hunit hF v boundary ?_ hx hratio
    hf hg hcut hM hgrowth (zeros f hf) (degree k) (fun P => (mem_zeros ..).mpr)
    (fun P hP => hred P ((mem_zeros ..).mp hP)) (fun P hP => hR P ((mem_zeros ..).mp hP)) ?_ ?_
  · intro a ha
    rw [← pole _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha)]
    exact Int.natCast_nonneg _
  · simpa only [dim] using hold
  · exact hnew

end Ordinary

end
end HereditaryAtomicity.PrimeCounterexample.CurveDivisorSupport
