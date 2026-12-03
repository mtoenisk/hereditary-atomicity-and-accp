import HereditaryAtomicity.ConductorBranches
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Topology.Order.Compact

/-!
# Source linear combinations realizing branchwise minima

The coefficient bound includes equality: at most `card k` proper vector
subspaces cannot cover a vector space over `k`.
-/

open scoped NNReal

noncomputable section
namespace HereditaryAtomicity

/-- The sharp finite covering bound over any field. -/
theorem exists_avoiding_submodules_of_card_le
    {ι k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (s : Finset ι) (W : ι → Submodule k V) (hW : ∀ i, W i ≠ ⊤)
    (hcard : (s.card : ℕ∞) ≤ ENat.card k) : ∃ x : V, ∀ i ∈ s, x ∉ W i := by
  classical
  by_cases hs : s = ∅
  · simp [hs]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let t := s.erase j
  have hct : (t.card : ℕ∞) < ENat.card k := by
    have hcs : t.card + 1 = s.card := Finset.card_erase_add_one hj
    have hnum : t.card < s.card := by omega
    exact lt_of_lt_of_le (by exact_mod_cast hnum) hcard
  have hproper := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt t W hW hct
  obtain ⟨x, hx⟩ : ∃ x : V, ∀ i ∈ t, x ∉ W i := by
    simpa only [Set.ssubset_univ_iff, Set.ne_univ_iff_exists_notMem,
      Set.mem_iUnion, not_exists, not_and, SetLike.mem_coe] using hproper
  by_cases hxj : x ∈ W j
  · obtain ⟨y, hy⟩ : ∃ y : V, y ∉ W j := by
      by_contra! h
      apply hW j
      exact top_unique (fun z _ => h z)
    by_contra! hc
    have hline : ∀ a : k, ∃ i : t, y + a • x ∈ W i := by
      intro a
      obtain ⟨i, his, hi⟩ := hc (y + a • x)
      have hij : i ≠ j := by
        intro heq
        subst i
        apply hy
        simpa using (W j).sub_mem hi ((W j).smul_mem a hxj)
      exact ⟨⟨i, Finset.mem_erase.mpr ⟨hij, his⟩⟩, hi⟩
    choose f hf using hline
    have hfinj : Function.Injective f := by
      intro a b hab
      have hmem : (a-b) • x ∈ W (f a) := by
        have := (W (f a)).sub_mem (hf a) (hab ▸ hf b)
        convert this using 1; module
      by_contra hab'
      exact hx (f a) (f a).property (((W (f a)).smul_mem_iff (sub_ne_zero.mpr hab')).mp hmem)
    have hle := ENat.card_le_card_of_injective hfinj
    have hle' : ENat.card k ≤ t.card := by simpa using hle
    exact (not_lt_of_ge hle') hct
  · refine ⟨x, fun i hi => ?_⟩
    by_cases hij : i = j
    · simpa [hij] using hxj
    · exact hx i (Finset.mem_erase.mpr ⟨hij, hi⟩)

/-- A finite family of nonzero residue-linear forms admits one tuple of actual
source lifts avoiding every kernel, including the sharp cardinal equality. -/
theorem exists_source_lifts_avoiding_residue_forms
    {R ι τ : Type*} [CommRing R] [IsLocalRing R] [Fintype ι] [Fintype τ]
    (E : ι → Type*) [∀ i, Field (E i)]
    (e : ∀ i, IsLocalRing.ResidueField R →+* E i)
    (α : ∀ i, τ → E i) (hα : ∀ i, ∃ j, α i j ≠ 0)
    (hcard : (Fintype.card ι : ℕ∞) ≤ ENat.card (IsLocalRing.ResidueField R)) :
    ∃ c : τ → R, ∀ i, ∑ j, e i (IsLocalRing.residue R (c j)) * α i j ≠ 0 := by
  classical
  let k := IsLocalRing.ResidueField R
  let : ∀ i, Algebra k (E i) := fun i => (e i).toAlgebra
  let L (i : ι) : (τ → k) →ₗ[k] E i :=
    { toFun := fun u => ∑ j, e i (u j) * α i j
      map_add' := by intro u w; simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a u; simp [Algebra.smul_def, mul_assoc, Finset.mul_sum, RingHom.algebraMap_toAlgebra] }
  have hL : ∀ i, LinearMap.ker (L i) ≠ ⊤ := by
    intro i hi
    obtain ⟨j, hj⟩ := hα i
    have hmem : Pi.single j 1 ∈ LinearMap.ker (L i) := by rw [hi]; trivial
    apply hj
    simpa [LinearMap.mem_ker, L, Pi.single_apply] using hmem
  obtain ⟨u, hu⟩ := exists_avoiding_submodules_of_card_le Finset.univ
    (fun i => LinearMap.ker (L i)) hL (by simpa using hcard)
  choose c hc using fun j => (IsLocalRing.residue_surjective (R := R)) (u j)
  refine ⟨c, fun i => ?_⟩
  simpa only [hc, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk] using
    hu i (Finset.mem_univ i)

/-- Linear gluing in a local source for at most as many dominating valuation
branches as residue-field elements. The coefficients belong to the source. -/
theorem exists_linear_combination_valuation_min_of_injective
    {R K ι τ : Type*} [CommRing R] [Field K] [Fintype ι] [Fintype τ] [Nonempty τ]
    [IsLocalRing R] (f0 : R →+* K) (hf0 : Function.Injective f0)
    (v : ι → Valuation K ℝ≥0)
    (hv : ∀ i (r : R), v i (f0 r) ≤ 1)
    (hcenter : ∀ i (r : R), v i (f0 r) = 1 → IsUnit r)
    (a : τ → R) (ha : ∀ j, a j ≠ 0)
    (hcard : (Fintype.card ι : ℕ∞) ≤ ENat.card (IsLocalRing.ResidueField R)) :
    ∃ c : τ → R, ∀ i, ∃ j,
      v i (f0 (∑ l, c l * a l)) = v i (f0 (a j)) ∧
      ∀ l, v i (f0 (a l)) ≤ v i (f0 (a j)) := by
  classical
  have ham : ∀ i, ∃ j, ∀ l, v i (f0 (a l)) ≤ v i (f0 (a j)) := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun l => v i (f0 (a l))) Finset.univ_nonempty
    exact ⟨j, fun l => hj l (Finset.mem_univ l)⟩
  choose j hj using ham
  let W (i : ι) := (v i).valuationSubring
  let f (i : ι) : R →+* W i := f0.codRestrict (W i).toSubring (hv i)
  let : ∀ i, IsLocalHom (f i) := fun i =>
    ⟨fun r hr => hcenter i r
      (coefficient_unit_value (W i).subtype (v i) (fun z => z.property) hr)⟩
  let e (i : ι) := IsLocalRing.ResidueField.map (f i)
  have haK : ∀ l, (f0 (a l)) ≠ 0 := fun l => (map_ne_zero_iff f0 hf0).mpr (ha l)
  let q (i : ι) (l : τ) : W i := ⟨(f0 (a l))/(f0 (a (j i))), by
    change v i ((f0 (a l))/(f0 (a (j i)))) ≤ 1
    rw [map_div₀]
    exact (div_le_one (pos_iff_ne_zero.mpr ((v i).ne_zero_iff.mpr (haK (j i))))).mpr (hj i l)⟩
  let α (i : ι) (l : τ) := IsLocalRing.residue (W i) (q i l)
  have hα : ∀ i, ∃ l, α i l ≠ 0 := by
    intro i
    refine ⟨j i, ?_⟩
    have hq : q i (j i) = 1 := by ext; simp [q, haK]
    simp only [α, hq, map_one, ne_eq, one_ne_zero, not_false_eq_true]
  obtain ⟨c, hc⟩ := exists_source_lifts_avoiding_residue_forms
    (fun i => IsLocalRing.ResidueField (W i)) e α hα hcard
  refine ⟨c, fun i => ⟨j i, ?_, hj i⟩⟩
  let z : W i := ∑ l, f i (c l) * q i l
  have hzu : IsUnit z := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit z).mp
    simpa only [z, map_sum, map_mul, α, e, IsLocalRing.ResidueField.map_residue] using hc i
  have hzv : v i (z : K) = 1 :=
    coefficient_unit_value (W i).subtype (v i) (fun y => y.property) hzu
  have heq : (f0 (∑ l, c l * a l)) = (z : K)*(f0 (a (j i))) := by
    change f0 (∑ l, c l * a l) = (W i).subtype z * (f0 (a (j i)))
    simp only [z, map_sum, map_mul]
    change (∑ l, (f0 (c l))*(f0 (a l))) =
      (∑ l, (f0 (c l))*((f0 (a l))/(f0 (a (j i)))))*(f0 (a (j i)))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    field_simp [haK]
  rw [heq, map_mul, hzv, one_mul]

/-- Actual finite linear gluing preserves a specified source ideal and gives
a nonzero element below every input profile. -/
theorem exists_finite_linear_profile_min_of_injective
    {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] [Nonempty ι]
    [IsLocalRing R] (f0 : R →+* K) (hf0 : Function.Injective f0)
    (v : ι → Valuation K ℝ≥0)
    (hv : ∀ i (r : R), v i (f0 r) ≤ 1)
    (hcenter : ∀ i (r : R), v i (f0 r) = 1 → IsUnit r)
    (I : Ideal R) (s : Finset R) (hs : s.Nonempty)
    (hmem : ∀ a ∈ s, a ∈ I) (hz : ∀ a ∈ s, a ≠ 0)
    (hcard : (Fintype.card ι : ℕ∞) ≤ ENat.card (IsLocalRing.ResidueField R)) :
    ∃ r : R, r ∈ I ∧ r ≠ 0 ∧ ∀ i, ∀ a ∈ s,
      realValuationOrder (v i) (f0 r) ≤ realValuationOrder (v i) (f0 a) := by
  classical
  let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  obtain ⟨c, hc⟩ := exists_linear_combination_valuation_min_of_injective f0 hf0 v hv hcenter
    (fun a : s => a.val) (fun a => hz a.val a.property) hcard
  let r : R := ∑ a : s, c a * a.val
  have hrI : r ∈ I := I.sum_mem (fun a _ => I.mul_mem_left (c a) (hmem a.val a.property))
  have hr0 : r ≠ 0 := by
    intro hr
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a, ha, _⟩ := hc i
    have hae : v i (f0 a.val) = 0 := by simpa only [r, hr, map_zero] using ha.symm
    exact hz a.val a.property ((map_eq_zero_iff f0 hf0).mp ((v i).zero_iff.mp hae))
  refine ⟨r, hrI, hr0, fun i a ha => ?_⟩
  obtain ⟨b, hb, hbmax⟩ := hc i
  apply (realValuationOrder_le_iff (v i) ((map_ne_zero_iff f0 hf0).mpr hr0)
    ((map_ne_zero_iff f0 hf0).mpr (hz a ha))).mpr
  exact hb.symm ▸ hbmax ⟨a, ha⟩

/-- Linear gluing in a local source for at most as many dominating valuation
branches as residue-field elements. The coefficients belong to the source. -/
theorem exists_linear_combination_valuation_min
    {K ι τ : Type*} [Field K] [Fintype ι] [Fintype τ] [Nonempty τ]
    (R : Subring K) [IsLocalRing R] (v : ι → Valuation K ℝ≥0)
    (hv : ∀ i (r : R), v i (r : K) ≤ 1)
    (hcenter : ∀ i (r : R), v i (r : K) = 1 → IsUnit r)
    (a : τ → R) (ha : ∀ j, a j ≠ 0)
    (hcard : (Fintype.card ι : ℕ∞) ≤ ENat.card (IsLocalRing.ResidueField R)) :
    ∃ c : τ → R, ∀ i, ∃ j,
      v i ((∑ l, c l * a l : R) : K) = v i (a j : K) ∧
      ∀ l, v i (a l : K) ≤ v i (a j : K) :=
  exists_linear_combination_valuation_min_of_injective R.subtype Subtype.val_injective
    v hv hcenter a ha hcard

/-- Actual finite linear gluing preserves a specified source ideal and gives
a nonzero element below every input profile. -/
theorem exists_finite_linear_profile_min
    {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
    (R : Subring K) [IsLocalRing R] (v : ι → Valuation K ℝ≥0)
    (hv : ∀ i (r : R), v i (r : K) ≤ 1)
    (hcenter : ∀ i (r : R), v i (r : K) = 1 → IsUnit r)
    (I : Ideal R) (s : Finset R) (hs : s.Nonempty)
    (hmem : ∀ a ∈ s, a ∈ I) (hz : ∀ a ∈ s, a ≠ 0)
    (hcard : (Fintype.card ι : ℕ∞) ≤ ENat.card (IsLocalRing.ResidueField R)) :
    ∃ r : R, r ∈ I ∧ r ≠ 0 ∧ ∀ i, ∀ a ∈ s,
      realValuationOrder (v i) r ≤ realValuationOrder (v i) a :=
  exists_finite_linear_profile_min_of_injective R.subtype Subtype.val_injective
    v hv hcenter I s hs hmem hz hcard

/-- Finite minimum realization turns separate maximum bounds into one common
pointwise bound on a compact space. -/
theorem exists_common_profile_floor
    {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : T → X → ℝ) (hf : ∀ t, Continuous (f t)) (c : ℝ)
    (hmin : ∀ s : Finset T, ∃ t, ∀ a ∈ s, ∀ x, f t x ≤ f a x)
    (hmax : ∀ t, ∃ x, c ≤ f t x) : ∃ x, ∀ t, c ≤ f t x := by
  classical
  have hclosed : ∀ t, IsClosed {x | c ≤ f t x} := fun t => isClosed_le continuous_const (hf t)
  have hfinite : ∀ s : Finset T, (⋂ t ∈ s, {x | c ≤ f t x}).Nonempty := by
    intro s
    obtain ⟨t, ht⟩ := hmin s
    obtain ⟨x, hx⟩ := hmax t
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun a ha => hx.trans (ht a ha x)
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨x, by simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hx⟩

/-- The common bound is exactly the infimum of attained profile maxima. -/
theorem exists_profile_floor_eq_inf_max
    {X T : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [Nonempty T]
    (f : T → X → ℝ) (hf : ∀ t, Continuous (f t))
    (hnonneg : ∀ t x, 0 ≤ f t x)
    (hmin : ∀ s : Finset T, ∃ t, ∀ a ∈ s, ∀ x, f t x ≤ f a x) :
    ∃ x, sInf (Set.range (fun t => f t x)) =
      sInf (Set.range (fun t => sSup (Set.range (f t)))) := by
  classical
  let c := sInf (Set.range (fun t => sSup (Set.range (f t))))
  have hmaxb : ∀ t, BddAbove (Set.range (f t)) := fun t =>
    (isCompact_range (hf t)).bddAbove
  have hnonempty : ∀ t, (Set.range (f t)).Nonempty := fun _ => Set.range_nonempty _
  have hcb : BddBelow (Set.range (fun t => sSup (Set.range (f t)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hnonneg t x).trans (le_csSup (hmaxb t) ⟨x, rfl⟩)
  obtain ⟨x, hx⟩ := exists_common_profile_floor f hf c hmin (fun t => by
    obtain ⟨y, hy⟩ := (isCompact_range (hf t)).sSup_mem (hnonempty t)
    refine ⟨y, ?_⟩
    rw [hy]
    exact csInf_le hcb ⟨t, rfl⟩)
  refine ⟨x, le_antisymm ?_ ?_⟩
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    have hb : BddBelow (Set.range (fun a => f a x)) :=
      ⟨0, by rintro _ ⟨a, rfl⟩; exact hnonneg a x⟩
    exact (csInf_le hb ⟨t, rfl⟩).trans (le_csSup (hmaxb t) ⟨x, rfl⟩)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hx t)

end HereditaryAtomicity
