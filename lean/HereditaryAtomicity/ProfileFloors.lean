import HereditaryAtomicity.BranchProfiles
import Factorization.Bounds
import HereditaryAtomicity.Seminormalization

/-!
# Branch floors and compact extraction of small normalization elements

A single actual valuation with a positive floor bounds all intrinsic nonunit
factorizations. Compactness and Bézout principalization convert pointwise
smallness into a single element of the prescribed actual ideal.
-/

noncomputable section
open Set
open scoped NNReal
namespace HereditaryAtomicity

variable {K : Type*} [Field K]

/-- A positive valuation floor gives the exact linear bound on intrinsic
factorizations; discreteness of the valuation is not required. -/
theorem factorization_card_mul_le_valuation_order
    {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* K) (hf : Function.Injective f) (v : Valuation K ℝ≥0)
    (hv : ∀ a : R, v (f a) ≤ 1)
    (ε : ℝ) (hfloor : ∀ a : R, a ≠ 0 → ¬ IsUnit a → ε ≤ realValuationOrder v (f a))
    {x : R} (hx : x ≠ 0) (factors : Multiset R)
    (hn : ∀ a ∈ factors, ¬ IsUnit a) (hfac : Associated factors.prod x) :
    (factors.card : ℝ) * ε ≤ realValuationOrder v (f x) := by
  apply Factorization.factorization_card_mul_le_realDegree
    (fun a => realValuationOrder v (f a)) _ _ hx ε _ _ factors hn hfac
  · intro a ha
    simp only [realValuationOrder, coefficient_unit_value f v hv ha,
      NNReal.coe_one, Real.log_one, neg_zero]
  · intro a b ha hb
    rw [map_mul, realValuationOrder_mul v
      ((map_ne_zero_iff f hf).mpr ha) ((map_ne_zero_iff f hf).mpr hb)]
  · intro a ha _
    exact (realValuationOrder_nonneg_iff v ((map_ne_zero_iff f hf).mpr ha)).mpr (hv a)
  · intro a ha _ hnu
    exact hfloor a ha hnu

/-- One positive branch floor proves bounded factorization. -/
theorem isBFDomain_of_valuation_floor
    {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* K) (hf : Function.Injective f) (v : Valuation K ℝ≥0)
    (hv : ∀ a : R, v (f a) ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hfloor : ∀ a : R, a ≠ 0 → ¬ IsUnit a → ε ≤ realValuationOrder v (f a)) :
    Factorization.IsBFDomain R := by
  intro x hx
  obtain ⟨N, hN⟩ := exists_nat_ge (realValuationOrder v (f x) / ε)
  refine ⟨N, fun factors hn hfac => ?_⟩
  have h := factorization_card_mul_le_valuation_order f hf v hv ε hfloor hx factors hn hfac
  exact_mod_cast ((le_div_iff₀ hε).mpr h).trans hN

section Branches
variable (B : Subring K) [IsFractionRing B K] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (t : B) (ht0 : t ≠ 0) (htJ : t ∈ Ideal.jacobson (⊥ : Ideal B))

/-- A pointwise positive floor on one actual branch bounds a literal source subring. -/
theorem isBFDomain_of_branchProfile_floor (R : Subring K) (hRB : R ≤ B)
    (P : MaximalSpectrum B) (ε : ℝ) (hε : 0 < ε)
    (hfloor : ∀ a : R, a ≠ 0 → ¬ IsUnit a → ε ≤ branchProfile B hB hfield t ht0 htJ a P) :
    Factorization.IsBFDomain R := by
  apply isBFDomain_of_valuation_floor R.subtype Subtype.val_injective
    (normalizedPrueferValuation B hB hfield t ht0 htJ P) _ ε hε hfloor
  intro a
  apply (normalizeRealValuation_le_one_iff _ _ _ _).mpr
  exact (mem_pruefer_iff_realValuations_le_one B hB hfield a).mp (hRB a.property) P

/-- Compactness extracts a finite list of actual ideal elements detecting every
branch below a prescribed threshold. -/
theorem exists_finite_profile_cover (I : Ideal B) (η : ℝ)
    (hsmall : ∀ P : MaximalSpectrum B, ∃ a : B, a ∈ I ∧ a ≠ 0 ∧
      branchProfile B hB hfield t ht0 htJ a P < η) :
    ∃ S : Finset B, S.Nonempty ∧ (∀ a ∈ S, a ∈ I ∧ a ≠ 0) ∧
      ∀ P : MaximalSpectrum B, ∃ a ∈ S, branchProfile B hB hfield t ht0 htJ a P < η := by
  classical
  have hJ0 : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥ := by
    intro h
    exact ht0 (Ideal.mem_bot.mp (h ▸ htJ))
  let : CompactSpace (MaximalSpectrum B) := compactSpace_maximalSpectrum_of_nonzero_jacobson hJ0
  choose a haI ha0 hasmall using hsmall
  let U : MaximalSpectrum B → Set (MaximalSpectrum B) :=
    fun P => {Q | branchProfile B hB hfield t ht0 htJ (a P) Q < η}
  have hopen : ∀ P, IsOpen (U P) := by
    intro P
    exact (continuous_branchProfile B hB hfield t ht0 htJ
      (Subtype.coe_ne_coe.mpr (ha0 P))).isOpen_preimage _ isOpen_Iio
  have hcover : Set.univ ⊆ ⋃ P, U P := by
    intro P _
    exact Set.mem_iUnion.mpr ⟨P, hasmall P⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hFcover : ∀ P, ∃ Q ∈ F, P ∈ U Q := by
    intro P
    simpa only [Set.mem_iUnion, Finset.mem_coe, exists_prop] using hF (Set.mem_univ P)
  obtain ⟨P⟩ := (inferInstance : Nonempty (MaximalSpectrum B))
  obtain ⟨Q, hQ, _⟩ := hFcover P
  refine ⟨F.image a, ⟨a Q, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨haI Q, ha0 Q⟩
  · intro P
    obtain ⟨Q, hQ, hPQ⟩ := hFcover P
    exact ⟨a Q, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩, hPQ⟩

/-- Pointwise coinitiality in an actual ideal yields one uniformly small
nonzero element of that ideal, using its finite generated subideal's generator. -/
theorem exists_uniformly_small_ideal_element (I : Ideal B) (η : ℝ)
    (hsmall : ∀ P : MaximalSpectrum B, ∃ a : B, a ∈ I ∧ a ≠ 0 ∧
      branchProfile B hB hfield t ht0 htJ a P < η) :
    ∃ g : B, g ∈ I ∧ g ≠ 0 ∧
      ∀ P : MaximalSpectrum B, branchProfile B hB hfield t ht0 htJ g P < η := by
  classical
  have hJ0 : Ideal.jacobson (⊥ : Ideal B) ≠ ⊥ := by
    intro h
    exact ht0 (Ideal.mem_bot.mp (h ▸ htJ))
  let : IsBezout B := isBezout_of_pruefer_of_nonzero_jacobson hB hJ0
  obtain ⟨S, hS, hSI, hcover⟩ := exists_finite_profile_cover B hB hfield t ht0 htJ I η hsmall
  let H := Ideal.span (S : Set B)
  let : H.IsPrincipal := IsBezout.isPrincipal_of_FG H ⟨S, rfl⟩
  let g := Submodule.IsPrincipal.generator H
  have hgH : g ∈ H := Submodule.IsPrincipal.generator_mem H
  have hHI : H ≤ I := Ideal.span_le.mpr fun a ha => (hSI a ha).1
  have hg0 : g ≠ 0 := by
    intro hg
    obtain ⟨a, ha⟩ := hS
    have hga : g ∣ a := (Submodule.IsPrincipal.mem_iff_generator_dvd H).mp
      (Ideal.subset_span ha)
    exact (hSI a ha).2 (by simpa [hg] using hga)
  refine ⟨g, hHI hgH, hg0, ?_⟩
  intro P
  obtain ⟨a, ha, hlt⟩ := hcover P
  have hga : g ∣ a := (Submodule.IsPrincipal.mem_iff_generator_dvd H).mp
    (Ideal.subset_span ha)
  obtain ⟨r, hr⟩ := hga
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hr; exact (hSI a ha).2 hr
  have hn : 0 ≤ branchProfile B hB hfield t ht0 htJ r P :=
    (mem_pruefer_iff_branchProfile_nonneg B hB hfield t ht0 htJ
      (Subtype.coe_ne_coe.mpr hr0)).mp r.property P
  have heq : branchProfile B hB hfield t ht0 htJ a P =
      branchProfile B hB hfield t ht0 htJ g P + branchProfile B hB hfield t ht0 htJ r P := by
    rw [hr]
    exact branchProfile_mul B hB hfield t ht0 htJ
      (Subtype.coe_ne_coe.mpr hg0) (Subtype.coe_ne_coe.mpr hr0) P
  linarith

/-- The source-facing form of compact extraction: pointwise small nonunits of
an integral local source give a uniformly small element of the extended maximal
ideal, hence of the actual Jacobson radical upstairs. -/
theorem exists_uniformly_small_integral_ideal_element
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra R B] [Algebra.IsIntegral R B]
    (hinj : Function.Injective (algebraMap R B)) (η : ℝ)
    (hsmall : ∀ P : MaximalSpectrum B, ∃ a : R, a ≠ 0 ∧ ¬ IsUnit a ∧
      branchProfile B hB hfield t ht0 htJ (algebraMap R B a) P < η) :
    ∃ g : B, g ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R B) ∧ g ≠ 0 ∧
      g ∈ Ideal.jacobson (⊥ : Ideal B) ∧
      ∀ P : MaximalSpectrum B, branchProfile B hB hfield t ht0 htJ g P < η := by
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
  have hI : I ≤ Ideal.jacobson (⊥ : Ideal B) := by
    rw [Ideal.map_le_iff_le_comap, jacobson_comap_eq_maximalIdeal R]
  obtain ⟨g, hgI, hg0, hg⟩ := exists_uniformly_small_ideal_element B hB hfield t ht0 htJ I η (by
    intro P
    obtain ⟨a, ha0, hanu, ha⟩ := hsmall P
    refine ⟨algebraMap R B a, Ideal.mem_map_of_mem _ hanu,
      (map_ne_zero_iff _ hinj).mpr ha0, ha⟩)
  exact ⟨g, hgI, hg0, hI hgI, hg⟩

end Branches
end HereditaryAtomicity
