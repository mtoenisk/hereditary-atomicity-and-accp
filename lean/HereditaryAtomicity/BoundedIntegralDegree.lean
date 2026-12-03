import HereditaryAtomicity.UniformThinning
import HereditaryAtomicity.CoefficientReturn
import HereditaryAtomicity.BranchProfiles
import HereditaryAtomicity.ProfileFloors
import HereditaryAtomicity.SeminormalBranches

/-!
# Bounded integral degree and positive valuation floors

Coefficient return replaces an uncontrolled finite cover by at most the integral
degree many source coefficients. A uniform bound for gluing those coefficients
therefore transfers a source floor to positive normalization elements.
-/

open scoped NNReal
noncomputable section
namespace HereditaryAtomicity

/-- Bounded integral degree and a uniform finite-source gluing bound transfer a
positive source sup floor to positive normalization elements. -/
theorem positive_normalization_floor_of_bounded_gluing
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ι : Type*} [Nonempty ι]
    (v : ι → Valuation K ℝ≥0) (hv : ∀ i r, v i (algebraMap R K r) ≤ 1)
    {d : ℕ} (hd : 0 < d) (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (L : ℝ) (hL : 0 < L)
    (hglue : ∀ T : Finset R, T.Nonempty → T.card ≤ d →
      (∀ c ∈ T, c ≠ 0 ∧ ¬ IsUnit c) →
      ∃ r : R, r ≠ 0 ∧ ¬ IsUnit r ∧ ∀ i, ∀ c ∈ T,
        realValuationOrder (v i) (algebraMap R K r) ≤
          L * realValuationOrder (v i) (algebraMap R K c))
    (hfloor : ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ i, ε ≤ realValuationOrder (v i) (algebraMap R K x)) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : integralClosure R K, g ≠ 0 →
      (∀ i, 0 < realValuationOrder (v i) (g : K)) →
      ∃ i, η ≤ realValuationOrder (v i) (g : K) := by
  obtain ⟨ε, hε, hfloor⟩ := hfloor
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨ε / (L * d), div_pos hε (mul_pos hL hdR), ?_⟩
  intro g hg hgp
  have hgK : (g : K) ≠ 0 := Subtype.coe_ne_coe.mpr hg
  obtain ⟨p, hp, hpd, hroot⟩ := hdeg g
  have hrootK : p.eval₂ (algebraMap R K) (g : K) = 0 := by
    simpa only [← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply,
      map_zero, Subalgebra.val_apply] using congrArg (integralClosure R K).val hroot
  obtain ⟨T, hTne, hTcard, hT, hcoeff⟩ := coefficient_return_finset
    (algebraMap R K) (IsFractionRing.injective R K) v hv p hp g hgK hgp hrootK
  obtain ⟨r, hr0, hrnu, hr⟩ := hglue T hTne (hTcard.trans hpd) hT
  obtain ⟨i, hi⟩ := hfloor r hr0 hrnu
  obtain ⟨c, hc, _, hcupper⟩ := hcoeff i
  refine ⟨i, (div_le_iff₀ (mul_pos hL hdR)).mpr ?_⟩
  have hpdR : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hpd
  calc
    ε ≤ realValuationOrder (v i) (algebraMap R K r) := hi
    _ ≤ L * realValuationOrder (v i) (algebraMap R K c) := hr i c hc
    _ ≤ L * (p.natDegree * realValuationOrder (v i) (g : K)) :=
      mul_le_mul_of_nonneg_left hcupper hL.le
    _ ≤ L * (d * realValuationOrder (v i) (g : K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpdR (hgp i).le) hL.le
    _ = realValuationOrder (v i) (g : K) * (L * d) := by ring

set_option maxHeartbeats 800000

section Local

variable (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
  [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [Ring.KrullDimLE 1 R] in
private theorem normalization_not_isField (hfield : ¬ IsField R) :
    ¬ IsField (integralClosure R K) :=
  fun h => hfield (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective R (integralClosure R K)) h)

omit [IsDomain R] [Ring.KrullDimLE 1 R] [IsFractionRing R K] in
/-- A source nonunit belongs to the actual normalization Jacobson radical. -/
theorem local_nonunit_mem_normalization_jacobson (x : R) (hx : ¬ IsUnit x) :
    algebraMap R (integralClosure R K) x ∈
      Ideal.jacobson (⊥ : Ideal (integralClosure R K)) := by
  change x ∈ (Ideal.jacobson (⊥ : Ideal (integralClosure R K))).comap
    (algebraMap R (integralClosure R K))
  rw [jacobson_comap_eq_maximalIdeal R]
  exact hx

/-- Actual maximal-normalization valuations, normalized at a specified source
nonzero nonunit. The construction does not require finitely many branches. -/
def localNormalizationValuations
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    MaximalSpectrum (integralClosure R K) → Valuation K ℝ≥0 := by
  let : IsFractionRing (integralClosure R K).toSubring K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    krullDimLE_one_of_integral R (integralClosure R K)
  exact normalizedPrueferValuation (integralClosure R K).toSubring hB
    (normalization_not_isField R K hfield) (algebraMap R (integralClosure R K) t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu)

/-- The real normalized profile on the actual maximal branches of the source
normalization. At zero this is the finite-order convention and no positivity is claimed. -/
def localNormalizationProfile
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (x : K) (P : MaximalSpectrum (integralClosure R K)) : ℝ :=
  realValuationOrder (localNormalizationValuations R K hfield hB t ht0 htnu P) x

/-- The nonnegative profile locus is precisely the actual normalization. -/
theorem mem_normalization_iff_localNormalizationProfile_nonneg
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) {x : K} (hx : x ≠ 0) :
    x ∈ integralClosure R K ↔
      ∀ P, 0 ≤ localNormalizationProfile R K hfield hB t ht0 htnu x P := by
  let : IsFractionRing (integralClosure R K).toSubring K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    krullDimLE_one_of_integral R (integralClosure R K)
  exact mem_pruefer_iff_branchProfile_nonneg (integralClosure R K).toSubring hB
    (normalization_not_isField R K hfield) (algebraMap R (integralClosure R K) t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu) hx

/-- Every source nonzero nonunit has one strictly positive lower bound across
all actual normalization branches. -/
theorem localNormalizationProfile_uniform_pos
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) (x : R)
    (hx0 : x ≠ 0) (hxnu : ¬ IsUnit x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P,
      ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  let : IsFractionRing (integralClosure R K).toSubring K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    krullDimLE_one_of_integral R (integralClosure R K)
  exact branchProfile_uniform_pos_of_jacobson (integralClosure R K).toSubring hB
    (normalization_not_isField R K hfield) (algebraMap R (integralClosure R K) t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))).mpr hx0)
    (local_nonunit_mem_normalization_jacobson R K x hxnu)

/-- At the normalization, a bounded integral degree and
absence of square-divisible source sequences force a positive sup floor. -/
theorem local_positive_sup_floor_of_no_squareDivisibleSequence
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (hdegree : HasBoundedIntegralDegree R (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hseq : ¬ ∃ a : ℕ → R, IsSquareDivisibleSequence a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu
        (algebraMap R K x) P := by
  obtain ⟨d, hd, hdeg⟩ := hdegree
  apply positive_uniform_floor_of_no_squareDivisibleSequence R K
    (localNormalizationValuations R K hfield hB t ht0 htnu) hd hdeg
  · intro z hz hzP
    exact (mem_normalization_iff_localNormalizationProfile_nonneg R K hfield hB
      t ht0 htnu hz).mpr hzP
  · exact localNormalizationProfile_uniform_pos R K hfield hB t ht0 htnu
  · exact hseq

/-- All actual source elements belong to each normalized valuation ring. -/
theorem localNormalizationValuations_le_one
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) (x : R) :
    localNormalizationValuations R K hfield hB t ht0 htnu P (algebraMap R K x) ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hxK : algebraMap R K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx
  apply (realValuationOrder_nonneg_iff _ hxK).mp
  exact (mem_normalization_iff_localNormalizationProfile_nonneg R K hfield hB
    t ht0 htnu hxK).mp ((integralClosure R K).algebraMap_mem x) P

/-- The single-branch positive floor gives BF of the actual source. -/
theorem isBFDomain_of_localNormalizationProfile_floor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hfloor : ∃ P : MaximalSpectrum (integralClosure R K), ∃ ε : ℝ, 0 < ε ∧
      ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
        localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P) :
    Factorization.IsBFDomain R := by
  obtain ⟨P, ε, hε, hfloor⟩ := hfloor
  exact isBFDomain_of_valuation_floor (algebraMap R K) (IsFractionRing.injective R K)
    (localNormalizationValuations R K hfield hB t ht0 htnu P)
    (localNormalizationValuations_le_one R K hfield hB t ht0 htnu P) ε hε hfloor

/-- The exact quantitative bound accompanying a positive actual branch floor. -/
theorem factorization_card_le_localNormalizationProfile_div_floor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) (ε : ℝ) (hε : 0 < ε)
    (hfloor : ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
      localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P)
    {z : R} (hz : z ≠ 0) (factors : Multiset R)
    (hn : ∀ a ∈ factors, ¬ IsUnit a) (hfac : Associated factors.prod z) :
    (factors.card : ℝ) ≤
      localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K z) P / ε := by
  apply (le_div_iff₀ hε).mpr
  exact factorization_card_mul_le_valuation_order (algebraMap R K)
    (IsFractionRing.injective R K)
    (localNormalizationValuations R K hfield hB t ht0 htnu P)
    (localNormalizationValuations_le_one R K hfield hB t ht0 htnu P)
    ε hfloor hz factors hn hfac

/-- Compactness and Bézout principalization complete the floor implication,
once the finite coefficient sets have a uniform source gluing bound. -/
theorem local_positive_branch_floor_of_bounded_gluing
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    {d : ℕ} (hd : 0 < d) (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (L : ℝ) (hL : 0 < L)
    (hglue : ∀ T : Finset R, T.Nonempty → T.card ≤ d →
      (∀ c ∈ T, c ≠ 0 ∧ ¬ IsUnit c) →
      ∃ r : R, r ≠ 0 ∧ ¬ IsUnit r ∧ ∀ P, ∀ c ∈ T,
        localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K r) P ≤
          L * localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K c) P)
    (hfloor : ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu
        (algebraMap R K x) P) :
    ∃ P : MaximalSpectrum (integralClosure R K), ∃ ε : ℝ, 0 < ε ∧
      ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
        localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  classical
  by_contra! h
  let B := (integralClosure R K).toSubring
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield := normalization_not_isField R K hfield
  let tB : B := algebraMap R (integralClosure R K) t
  have htB0 : tB ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr ht0
  have htBJ : tB ∈ Ideal.jacobson (⊥ : Ideal B) :=
    local_nonunit_mem_normalization_jacobson R K t htnu
  obtain ⟨η, hη, hnormfloor⟩ := positive_normalization_floor_of_bounded_gluing R K
    (localNormalizationValuations R K hfield hB t ht0 htnu)
    (localNormalizationValuations_le_one R K hfield hB t ht0 htnu)
    hd hdeg L hL hglue hfloor
  have hsmall : ∀ P : MaximalSpectrum B, ∃ a : B,
      a ∈ Ideal.jacobson (⊥ : Ideal B) ∧ a ≠ 0 ∧
      branchProfile B hB hBfield tB htB0 htBJ a P < η := by
    intro P
    obtain ⟨x, hx0, hxnu, hxsmall⟩ := h P η hη
    refine ⟨algebraMap R B x, local_nonunit_mem_normalization_jacobson R K x hxnu,
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hx0, ?_⟩
    exact hxsmall
  obtain ⟨g, hgJ, hg0, hgsmall⟩ := exists_uniformly_small_ideal_element B hB hBfield
    tB htB0 htBJ (Ideal.jacobson (⊥ : Ideal B)) η hsmall
  obtain ⟨P, hP⟩ := hnormfloor g hg0
    (fun P => branchProfile_pos_of_jacobson B hB hBfield tB htB0 htBJ hg0 hgJ P)
  exact (not_le_of_gt (hgsmall P)) hP

end Local
end HereditaryAtomicity
