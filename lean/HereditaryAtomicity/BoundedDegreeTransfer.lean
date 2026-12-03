import HereditaryAtomicity.BoundedIntegralDegree
import HereditaryAtomicity.FiniteResidueGluing
import HereditaryAtomicity.LinearResidueGluing
import HereditaryAtomicity.IntegralDegreeBranches
import HereditaryAtomicity.SemilocalBranchBF
import HereditaryAtomicity.HADirectedExclusion

/-!
# The bounded-integral-degree equivalence and hereditary consequences

Both finite and infinite source residue fields are covered. Ordinary atomicity,
a nonzero conductor, finite normalization and a finite number of branches are
not hypotheses of the local equivalence.
-/

noncomputable section
open scoped NNReal
namespace HereditaryAtomicity

set_option maxHeartbeats 1200000

section Local
variable (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
  [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Actual normalization branches reflect source units. -/
theorem localNormalizationValuations_reflect_units
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) (x : R)
    (hx : localNormalizationValuations R K hfield hB t ht0 htnu P
      (algebraMap R K x) = 1) : IsUnit x := by
  by_contra hnu
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  obtain ⟨ε, hε, hmin⟩ := localNormalizationProfile_uniform_pos R K hfield hB
    t ht0 htnu x hx0 hnu
  have hz : localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P = 0 := by
    simp only [localNormalizationProfile, realValuationOrder, hx,
      NNReal.coe_one, Real.log_one, neg_zero]
  have := hmin P
  linarith

/-- Both residue cases give a uniform gluing cost for the bounded coefficient
sets of monic equations. -/
theorem local_bounded_integral_degree_gluing
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    {d : ℕ} (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    ∃ L : ℝ, 0 < L ∧ ∀ T : Finset R, T.Nonempty → T.card ≤ d →
      (∀ c ∈ T, c ≠ 0 ∧ ¬ IsUnit c) →
      ∃ r : R, r ≠ 0 ∧ ¬ IsUnit r ∧ ∀ P, ∀ c ∈ T,
        localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K r) P ≤
          L * localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K c) P := by
  classical
  let B := (integralClosure R K).toSubring
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : IsScalarTower R B K := inferInstanceAs (IsScalarTower R (integralClosure R K) K)
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield : ¬ IsField B := fun h => hfield
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R B) h)
  let tB : B := algebraMap R B t
  have htB0 : tB ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr ht0
  have htBJ : tB ∈ Ideal.jacobson (⊥ : Ideal B) :=
    local_nonunit_mem_normalization_jacobson R K t htnu
  cases finite_or_infinite (IsLocalRing.ResidueField R) with
  | inl hk =>
    let : Finite (IsLocalRing.ResidueField R) := hk
    refine ⟨((d + 1 : ℕ) : ℝ)^(d-1), by positivity, ?_⟩
    intro T hT hTd hTc
    obtain ⟨r, hr0, hrm, hr⟩ := finite_residue_finset_gluing R K B hB hBfield tB htB0 htBJ
      hdeg T hT (fun c hc => hTc c hc)
    refine ⟨r, hr0, hrm, fun P c hc => ?_⟩
    have hcn : 0 ≤ localNormalizationProfile R K hfield hB t ht0 htnu
        (algebraMap R K c) P := by
      apply (realValuationOrder_nonneg_iff _
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hTc c hc).1)).mpr
      exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P c
    exact (hr P c hc).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d) : (1 : ℝ) ≤ (d+1 : ℕ))
        (Nat.sub_le_sub_right hTd 1)) hcn)
  | inr hk =>
    let : Infinite (IsLocalRing.ResidueField R) := hk
    have hkcard : (d : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField R) :=
      Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk _)
    let : Finite (MaximalSpectrum (integralClosure R K)) :=
      finite_maximalSpectrum_of_integralDegree R (integralClosure R K) hdeg hkcard
    let : Fintype (MaximalSpectrum (integralClosure R K)) := Fintype.ofFinite _
    refine ⟨1, zero_lt_one, ?_⟩
    intro T hT _ hTc
    obtain ⟨r, hrm, hr0, hr⟩ := exists_finite_linear_profile_min_of_injective
      (algebraMap R K) (IsFractionRing.injective R K)
      (localNormalizationValuations R K hfield hB t ht0 htnu)
      (localNormalizationValuations_le_one R K hfield hB t ht0 htnu)
      (localNormalizationValuations_reflect_units R K hfield hB t ht0 htnu)
      (IsLocalRing.maximalIdeal R) T hT (fun c hc => (hTc c hc).2)
      (fun c hc => (hTc c hc).1) (by simp)
    exact ⟨r, hr0, hrm, by simpa only [one_mul, localNormalizationProfile] using hr⟩

/-- A positive supremum floor gives a positive floor at one actual branch
for every residue field, with bounded integral degree and no conductor assumption. -/
theorem local_positive_branch_floor_of_bounded_integral_degree
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (hdegree : HasBoundedIntegralDegree R (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hfloor : ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu
        (algebraMap R K x) P) :
    ∃ P : MaximalSpectrum (integralClosure R K), ∃ ε : ℝ, 0 < ε ∧
      ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
        localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  obtain ⟨d, hd, hdeg⟩ := hdegree
  obtain ⟨L, hL, hglue⟩ := local_bounded_integral_degree_gluing R K hfield hB hdeg t ht0 htnu
  exact local_positive_branch_floor_of_bounded_gluing R K hfield hB hd hdeg
    t ht0 htnu L hL hglue hfloor

/-- All six local conditions, under the actual bounded
normalization-degree hypothesis, in every characteristic and residue field. -/
theorem bounded_integral_degree_iff
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (hdegree : HasBoundedIntegralDegree R (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    (Factorization.IsBFDomain R ↔ WfDvdMonoid R) ∧
    (Factorization.IsBFDomain R ↔
      ¬ ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsDirectedPrincipal I ∧ I * I = I) ∧
    (Factorization.IsBFDomain R ↔ ¬ ∃ a : ℕ → R, IsSquareDivisibleSequence a) ∧
    (Factorization.IsBFDomain R ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
        ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu
          (algebraMap R K x) P) ∧
    (Factorization.IsBFDomain R ↔
      ∃ P : MaximalSpectrum (integralClosure R K), ∃ ε : ℝ, 0 < ε ∧
        ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
          localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P) := by
  let A := Factorization.IsBFDomain R
  let B := WfDvdMonoid R
  let C := ¬ ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsDirectedPrincipal I ∧ I * I = I
  let D := ¬ ∃ a : ℕ → R, IsSquareDivisibleSequence a
  let E := ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
    ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P
  let F := ∃ P : MaximalSpectrum (integralClosure R K), ∃ ε : ℝ, 0 < ε ∧
    ∀ x : R, x ≠ 0 → ¬ IsUnit x → ε ≤
      localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P
  have hAB : A → B := Factorization.IsBFDomain.wfDvdMonoid
  have hBC : B → C := by
    rintro h ⟨I, hI0, hItop, hI, hi⟩
    exact not_wfDvdMonoid_of_directedPrincipal_idempotent hI0 hItop hI hi h
  have hCD : C ↔ D := not_congr exists_directedPrincipal_idempotent_iff_squareDivisibleSequence
  have hDE : D → E := local_positive_sup_floor_of_no_squareDivisibleSequence
    R K hfield hB hdegree t ht0 htnu
  have hEF : E → F := local_positive_branch_floor_of_bounded_integral_degree
    R K hfield hB hdegree t ht0 htnu
  have hFA : F → A := isBFDomain_of_localNormalizationProfile_floor R K hfield hB t ht0 htnu
  have hCA : C → A := fun h => hFA (hEF (hDE (hCD.mp h)))
  have hDA : D → A := fun h => hFA (hEF (hDE h))
  have hEA : E → A := fun h => hFA (hEF h)
  exact ⟨⟨hAB, fun h => hCA (hBC h)⟩,
    ⟨fun h => hBC (hAB h), hCA⟩,
    ⟨fun h => hCD.mp (hBC (hAB h)), hDA⟩,
    ⟨fun h => hDE (hCD.mp (hBC (hAB h))), hEA⟩,
    ⟨fun h => hEF (hDE (hCD.mp (hBC (hAB h)))), hFA⟩⟩

/-- A source-facing BF endpoint with no chosen normalizing element in its
hypotheses and no residual gluing or profile assumption. -/
theorem isBFDomain_of_no_directedPrincipal_idempotent_of_bounded_integral_degree
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (hdegree : HasBoundedIntegralDegree R (integralClosure R K))
    (hI : ¬ ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsDirectedPrincipal I ∧ I * I = I) :
    Factorization.IsBFDomain R := by
  have hm0 : IsLocalRing.maximalIdeal R ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance hfield
  obtain ⟨t, htm, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  exact (bounded_integral_degree_iff R K hfield hB hdegree t ht0 htm).2.1.mpr hI

end Local

/-- The bounded-factorization consequence at one actual maximal stalk, including field sources. -/
theorem isBFDomain_of_bounded_integral_degree_at_maximal_stalk
    (D K : Type*) [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hD : Factorization.IsHereditarilyAtomic D) (M : MaximalSpectrum D)
    (hdegree : HasBoundedIntegralDegree
      (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors)
      (integralClosure (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors) K)) :
    Factorization.IsBFDomain (Localization.subalgebra.ofField K M.asIdeal.primeCompl
      M.asIdeal.primeCompl_le_nonZeroDivisors) := by
  let : Ring.KrullDimLE 1 D := semilocal_dimensionLE_one hD
  let T := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let : Ring.KrullDimLE 1 T := by
    apply Ring.krullDimLE_iff.mpr
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.asIdeal]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans
      (Ring.krullDimLE_iff.mp inferInstance)
  let : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T M.asIdeal
  by_cases hfield : IsField T
  · let : Field T := hfield.toField
    exact Factorization.isBFDomain_of_field T
  let U := (integralClosure T K).toSubring
  let : IsFractionRing U K := normalization_isFractionRing T K
  let : IsIntegrallyClosed U :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  have hDU : ∀ r : D, algebraMap D K r ∈ U := by
    intro r
    change algebraMap D K r ∈ integralClosure T K
    have h := (integralClosure T K).algebraMap_mem (algebraMap D T r)
    simpa only [← IsScalarTower.algebraMap_apply] using h
  have hU : IsPrueferDomain U :=
    (semilocal_integrallyClosed_overring_structure hD K U hDU).1
  apply isBFDomain_of_no_directedPrincipal_idempotent_of_bounded_integral_degree
    T K hfield hU hdegree
  rintro ⟨I, hI0, hItop, hI, hidem⟩
  exact semilocal_no_directedPrincipal_idempotent_localization hD M T I hI0 hItop hI hidem

/-- Local bounded integral degrees at every actual maximal stalk suffice for
hereditary BF of a semilocal HA domain. The bound may vary with the stalk. -/
theorem hereditarilyBF_of_local_bounded_integral_degree
    (D K : Type*) [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hD : Factorization.IsHereditarilyAtomic D)
    (hdegree : ∀ M : MaximalSpectrum D, HasBoundedIntegralDegree
      (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors)
      (integralClosure (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors) K)) :
    Factorization.IsHereditarilyBF D := by
  apply semilocal_hereditarilyBF hD
  apply isBFDomain_of_embedded_maximal_localizations D K
  intro M
  exact isBFDomain_of_bounded_integral_degree_at_maximal_stalk D K hD M (hdegree M)

/-- A global bound on actual normalization integral degree supplies the local
bounds and gives hereditary BF, in every characteristic and residue field. -/
theorem hereditarilyBF_of_bounded_integral_degree
    (D K : Type*) [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hD : Factorization.IsHereditarilyAtomic D)
    (hdegree : HasBoundedIntegralDegree D (integralClosure D K)) :
    Factorization.IsHereditarilyBF D := by
  obtain ⟨d, hd, hdeg⟩ := hdegree
  apply hereditarilyBF_of_local_bounded_integral_degree D K hD
  intro M
  exact ⟨d, hd, integralDegreeLE_normalization_localization D K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors hdeg⟩

end HereditaryAtomicity
