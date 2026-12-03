import HereditaryAtomicity.BoundedDegreeTransfer

/-!
# Infimum semantics of the normalized branch floors

The sup floor is the infimum of the attained maxima of source-nonunit profiles.
The pointwise floor is the infimum at one actual normalization branch. These are
real infima over the literal nonzero nonunits of the source ring.
-/

noncomputable section
namespace HereditaryAtomicity
open scoped NNReal

set_option maxHeartbeats 1200000

private theorem sInf_range_pos_iff_uniform_lower_bound
    {T : Type*} [Nonempty T] (f : T → ℝ) (hf : BddBelow (Set.range f)) :
    0 < sInf (Set.range f) ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ f t := by
  constructor
  · intro h
    exact ⟨_, h, fun t => csInf_le hf ⟨t, rfl⟩⟩
  · rintro ⟨ε, hε, h⟩
    exact hε.trans_le (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t))

section Local
variable (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
  [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The actual infimum of nonzero source nonunit orders at one branch. -/
def localNormalizationBranchFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) : ℝ :=
  sInf (Set.range (fun x : {x : R // x ≠ 0 ∧ ¬ IsUnit x} =>
    localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val) P))

/-- The actual infimum of the attained maxima of source-nonunit profiles. -/
def localNormalizationSupFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) : ℝ :=
  sInf (Set.range (fun x : {x : R // x ≠ 0 ∧ ¬ IsUnit x} =>
    sSup (Set.range (localNormalizationProfile R K hfield hB t ht0 htnu
      (algebraMap R K x.val)))))

/-- Extrema are attained on the actual branch spectrum. -/
theorem localNormalizationProfile_exists_extrema
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) {x : K} (hx : x ≠ 0) :
    ∃ Pmin Pmax : MaximalSpectrum (integralClosure R K), ∀ P,
      localNormalizationProfile R K hfield hB t ht0 htnu x Pmin ≤
        localNormalizationProfile R K hfield hB t ht0 htnu x P ∧
      localNormalizationProfile R K hfield hB t ht0 htnu x P ≤
        localNormalizationProfile R K hfield hB t ht0 htnu x Pmax := by
  let B := (integralClosure R K).toSubring
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : IsScalarTower R B K := inferInstanceAs (IsScalarTower R (integralClosure R K) K)
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield : ¬ IsField (integralClosure R K) := fun h => hfield
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R _) h)
  exact branchProfile_exists_extrema (integralClosure R K).toSubring hB hBfield
    (algebraMap R (integralClosure R K) t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R _)).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu) hx

/-- Positivity of the pointwise infimum is exactly a positive uniform lower
bound at that actual branch. -/
theorem localNormalizationBranchFloor_pos_iff
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) :
    0 < localNormalizationBranchFloor R K hfield hB t ht0 htnu P ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
        ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  let S := {x : R // x ≠ 0 ∧ ¬ IsUnit x}
  let : Nonempty S := ⟨⟨t, ht0, htnu⟩⟩
  let f : S → ℝ := fun x =>
    localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val) P
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    apply (realValuationOrder_nonneg_iff _
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)).mpr
    exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P x.val
  change 0 < sInf (Set.range f) ↔ _
  rw [sInf_range_pos_iff_uniform_lower_bound f hb]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun x hx0 hxnu => h ⟨x, hx0, hxnu⟩⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun x => h x.val x.property.1 x.property.2⟩

/-- Positivity of the actual sup-floor infimum is precisely the branch-detected
positive bound appearing in the six-way bounded-degree theorem. -/
theorem localNormalizationSupFloor_pos_iff
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    0 < localNormalizationSupFloor R K hfield hB t ht0 htnu ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
        ∃ P, ε ≤ localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  classical
  let S := {x : R // x ≠ 0 ∧ ¬ IsUnit x}
  let : Nonempty S := ⟨⟨t, ht0, htnu⟩⟩
  let f : S → MaximalSpectrum (integralClosure R K) → ℝ := fun x =>
    localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val)
  have hext (x : S) : ∃ Pmin Pmax, ∀ P, f x Pmin ≤ f x P ∧ f x P ≤ f x Pmax :=
    localNormalizationProfile_exists_extrema R K hfield hB t ht0 htnu
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)
  have hb (x : S) : BddAbove (Set.range (f x)) := by
    obtain ⟨_, Pmax, hmax⟩ := hext x
    exact ⟨f x Pmax, by rintro _ ⟨P, rfl⟩; exact (hmax P).2⟩
  have hnonneg (x : S) (P) : 0 ≤ f x P := by
    apply (realValuationOrder_nonneg_iff _
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)).mpr
    exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P x.val
  have hbmax : BddBelow (Set.range (fun x : S => sSup (Set.range (f x)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (MaximalSpectrum (integralClosure R K)))
    exact (hnonneg x P).trans (le_csSup (hb x) ⟨P, rfl⟩)
  change 0 < sInf (Set.range (fun x : S => sSup (Set.range (f x)))) ↔ _
  rw [sInf_range_pos_iff_uniform_lower_bound _ hbmax]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun x hx0 hxnu => ?_⟩
    let a : S := ⟨x, hx0, hxnu⟩
    obtain ⟨_, Pmax, hmax⟩ := hext a
    refine ⟨Pmax, (h a).trans ?_⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨P, rfl⟩; exact (hmax P).2)
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun x => ?_⟩
    obtain ⟨P, hP⟩ := h x.val x.property.1 x.property.2
    exact hP.trans (le_csSup (hb x) ⟨P, rfl⟩)


/-- Every literal source nonunit bounds its actual pointwise infimum. -/
theorem localNormalizationBranchFloor_le
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) (x : R)
    (hx0 : x ≠ 0) (hxnu : ¬ IsUnit x) :
    localNormalizationBranchFloor R K hfield hB t ht0 htnu P ≤
      localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x) P := by
  let f : {x : R // x ≠ 0 ∧ ¬ IsUnit x} → ℝ := fun a =>
    localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K a.val) P
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    apply (realValuationOrder_nonneg_iff _
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr a.property.1)).mpr
    exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P a.val
  exact csInf_le hb (Set.mem_range_self (⟨x, hx0, hxnu⟩ : {x : R // x ≠ 0 ∧ ¬ IsUnit x}))

/-- The source-facing exact quantitative bound uses the actual infimum,
not an auxiliary chosen lower bound. No degree bound is required here. -/
theorem factorization_card_le_localNormalizationProfile_div_branchFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K))
    (hP : 0 < localNormalizationBranchFloor R K hfield hB t ht0 htnu P)
    {z : R} (hz : z ≠ 0) (factors : Multiset R)
    (hn : ∀ a ∈ factors, ¬ IsUnit a) (hfac : Associated factors.prod z) :
    (factors.card : ℝ) ≤
      localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K z) P /
        localNormalizationBranchFloor R K hfield hB t ht0 htnu P :=
  factorization_card_le_localNormalizationProfile_div_floor R K hfield hB t ht0 htnu
    P _ hP (localNormalizationBranchFloor_le R K hfield hB t ht0 htnu P) hz factors hn hfac

/-- The six-way theorem with valuation floors defined by infima. -/
theorem bounded_integral_degree_inf_floor_iff
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (hdegree : HasBoundedIntegralDegree R (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    (Factorization.IsBFDomain R ↔ WfDvdMonoid R) ∧
    (Factorization.IsBFDomain R ↔
      ¬ ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsDirectedPrincipal I ∧ I * I = I) ∧
    (Factorization.IsBFDomain R ↔ ¬ ∃ a : ℕ → R, IsSquareDivisibleSequence a) ∧
    (Factorization.IsBFDomain R ↔
      0 < localNormalizationSupFloor R K hfield hB t ht0 htnu) ∧
    (Factorization.IsBFDomain R ↔
      ∃ P, 0 < localNormalizationBranchFloor R K hfield hB t ht0 htnu P) := by
  obtain ⟨hAB, hAC, hAD, hAE, hAF⟩ :=
    bounded_integral_degree_iff R K hfield hB hdegree t ht0 htnu
  refine ⟨hAB, hAC, hAD,
    hAE.trans (localNormalizationSupFloor_pos_iff R K hfield hB t ht0 htnu).symm,
    hAF.trans ?_⟩
  exact exists_congr (fun P =>
    (localNormalizationBranchFloor_pos_iff R K hfield hB t ht0 htnu P).symm)

/-- Every pointwise infimum is bounded by the infimum of profile maxima. -/
theorem localNormalizationBranchFloor_le_supFloor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (P : MaximalSpectrum (integralClosure R K)) :
    localNormalizationBranchFloor R K hfield hB t ht0 htnu P ≤
      localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  let S := {x : R // x ≠ 0 ∧ ¬ IsUnit x}
  let : Nonempty S := ⟨⟨t, ht0, htnu⟩⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have hb : BddAbove (Set.range
      (localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val))) := by
    obtain ⟨_, Pmax, hmax⟩ := localNormalizationProfile_exists_extrema R K hfield hB t ht0 htnu
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)
    exact ⟨_, by rintro _ ⟨Q, rfl⟩; exact (hmax Q).2⟩
  exact (localNormalizationBranchFloor_le R K hfield hB t ht0 htnu P x.val
    x.property.1 x.property.2).trans (le_csSup hb ⟨P, rfl⟩)

/-- Few actual normalization branches give a branch attaining the exact
sup floor. The cardinal threshold includes equality. -/
theorem localNormalization_exists_branchFloor_eq_supFloor_of_few_branches
    [Finite (MaximalSpectrum (integralClosure R K))]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t)
    (hcard : ENat.card (MaximalSpectrum (integralClosure R K)) ≤
      ENat.card (IsLocalRing.ResidueField R)) :
    ∃ P, localNormalizationBranchFloor R K hfield hB t ht0 htnu P =
      localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  classical
  let : Fintype (MaximalSpectrum (integralClosure R K)) := Fintype.ofFinite _
  let S := {x : R // x ≠ 0 ∧ ¬ IsUnit x}
  let : Nonempty S := ⟨⟨t, ht0, htnu⟩⟩
  let f : S → MaximalSpectrum (integralClosure R K) → ℝ := fun x =>
    localNormalizationProfile R K hfield hB t ht0 htnu (algebraMap R K x.val)
  have hf (x : S) : Continuous (f x) := by
    let B := (integralClosure R K).toSubring
    let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
    let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
    let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
    let : IsScalarTower R B K := inferInstanceAs (IsScalarTower R (integralClosure R K) K)
    let : IsFractionRing B K := normalization_isFractionRing R K
    let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
    have hBfield : ¬ IsField B := fun h => hfield
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R B) h)
    exact continuous_branchProfile B hB hBfield (algebraMap R B t)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr ht0)
      (local_nonunit_mem_normalization_jacobson R K t htnu)
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)
  have hnonneg (x : S) (P) : 0 ≤ f x P := by
    apply (realValuationOrder_nonneg_iff _
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr x.property.1)).mpr
    exact localNormalizationValuations_le_one R K hfield hB t ht0 htnu P x.val
  have hmin (s : Finset S) : ∃ r : S, ∀ a ∈ s, ∀ P, f r P ≤ f a P := by
    by_cases hs : s.Nonempty
    · let T : Finset R := s.image Subtype.val
      have hT : T.Nonempty := hs.image _
      have hmem (a : R) (ha : a ∈ T) : a ∈ IsLocalRing.maximalIdeal R := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        exact x.property.2
      have hz (a : R) (ha : a ∈ T) : a ≠ 0 := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        exact x.property.1
      obtain ⟨r, hrm, hr0, hr⟩ := exists_finite_linear_profile_min_of_injective
        (algebraMap R K) (IsFractionRing.injective R K)
        (localNormalizationValuations R K hfield hB t ht0 htnu)
        (localNormalizationValuations_le_one R K hfield hB t ht0 htnu)
        (localNormalizationValuations_reflect_units R K hfield hB t ht0 htnu)
        (IsLocalRing.maximalIdeal R) T hT hmem hz (by simpa using hcard)
      exact ⟨⟨r, hr0, hrm⟩, fun a ha P => hr P a.val (Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩
    · exact ⟨⟨t, ht0, htnu⟩, fun a ha => (hs ⟨a, ha⟩).elim⟩
  exact exists_profile_floor_eq_inf_max f hf hnonneg hmin

/-- The large-residue clause of the bounded-degree criterion, using the actual monic degree
bound: there are at most `d` branches and one attains the exact sup floor. -/
theorem bounded_integral_degree_large_residue_floor
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    {d : ℕ} (hdeg : IntegralDegreeLE R (integralClosure R K) d)
    (hk : (d : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField R))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    Cardinal.mk (MaximalSpectrum (integralClosure R K)) ≤ (d : Cardinal) ∧
      ∃ P, localNormalizationBranchFloor R K hfield hB t ht0 htnu P =
        localNormalizationSupFloor R K hfield hB t ht0 htnu := by
  have hcount := maximalSpectrum_card_le_integralDegree R (integralClosure R K) hdeg hk
  refine ⟨hcount, ?_⟩
  let : Finite (MaximalSpectrum (integralClosure R K)) :=
    finite_maximalSpectrum_of_integralDegree R (integralClosure R K) hdeg hk
  apply localNormalization_exists_branchFloor_eq_supFloor_of_few_branches R K hfield hB t ht0 htnu
  exact (Cardinal.toENat_le_natCast.mpr hcount).trans (Cardinal.natCast_le_toENat.mpr hk.le)

end Local
end HereditaryAtomicity
