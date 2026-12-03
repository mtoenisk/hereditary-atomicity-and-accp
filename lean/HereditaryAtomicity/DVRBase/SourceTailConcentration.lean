import HereditaryAtomicity.DVRBase.SemilocalReduction
import HereditaryAtomicity.DVRBase.BlockDegrees
import HereditaryAtomicity.MaximalSpectrumCompact
import Mathlib.Topology.Compactness.Compact

/-! Actual Zariski tail concentration in source regularity loci. -/

noncomputable section
namespace HereditaryAtomicity.DVRBase
variable {K : Type*} [Field K]

theorem isOpen_source_regularity (G : Subring K) [IsFractionRing G K] (f : K) :
    IsOpen {M : MaximalSpectrum G | f ∈ sourceMaximalStalk G M} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro M hf
  change ∃ (a s : G) (_ : s ∈ M.asIdeal.primeCompl),
    f = (a : K) * (s : K)⁻¹ at hf
  obtain ⟨a, s, hs, heq⟩ := hf
  refine ⟨MaximalSpectrum.toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen s : Set _),
    ?_, (PrimeSpectrum.isOpen_basicOpen).preimage MaximalSpectrum.toPrimeSpectrum_continuous, ?_⟩
  · intro Q hQ
    exact ⟨a, s, hQ, heq⟩
  · exact hs

/-- The literal union of supports of ratios from stage N onward. -/
def maximalRatioTail {A : Type*} [CommRing A] (y : ℕ → A) (N : ℕ) :
    Set (MaximalSpectrum A) := {M | ∃ n, N ≤ n ∧ y n ∈ M.asIdeal}

/-- The closed-tail core, with closures in the actual maximal Zariski space. -/
def maximalClosedTailCore {A : Type*} [CommRing A] (y : ℕ → A) :
    Set (MaximalSpectrum A) := ⋂ N, closure (maximalRatioTail y N)

theorem maximalRatioTail_antitone {A : Type*} [CommRing A] (y : ℕ → A) :
    Antitone (maximalRatioTail y) := by
  intro n m hnm Q hQ
  obtain ⟨i, hi, hQi⟩ := hQ
  exact ⟨i, hnm.trans hi, hQi⟩

/-- Tail concentration at all nonunit ratio stalks, from actual regularity
on the closed-tail core. Compactness is purely Zariski; no separation is used. -/
theorem exists_tail_source_regularity (G : Subring K) [IsFractionRing G K]
    (y : ℕ → G) (f : K)
    (hf : ∀ M ∈ maximalClosedTailCore y, f ∈ sourceMaximalStalk G M) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ M : MaximalSpectrum G,
      ¬ IsUnit (sourceMaximalMap G M (y n)) → f ∈ sourceMaximalStalk G M := by
  let : CompactSpace (MaximalSpectrum G) := compactSpace_maximalSpectrum G
  have hdir : Directed (· ⊇ ·) (fun N => closure (maximalRatioTail y N)) := by
    intro n m
    exact ⟨max n m, closure_mono (maximalRatioTail_antitone y (le_max_left n m)),
      closure_mono (maximalRatioTail_antitone y (le_max_right n m))⟩
  obtain ⟨N, hN⟩ := exists_subset_nhds_of_compactSpace hdir (fun _ => isClosed_closure)
    ((isOpen_source_regularity G f).mem_nhdsSet.mpr hf)
  refine ⟨N, fun n hn M hM => hN ?_⟩
  apply subset_closure
  exact ⟨n, hn, not_not.mp (fun h => hM ((isUnit_sourceMaximalMap_iff G M (y n)).mpr h))⟩

/-- Successive blocks selected at increasing starting indices inherit the
actual eventual regularity of the original ratio supports. -/
theorem exists_tail_sourceBlock_regularity (G : Subring K) [IsFractionRing G K]
    (t : ℕ → G) (a l : ℕ → ℕ) (ha : StrictMono a) (f : K)
    (hf : ∀ M ∈ maximalClosedTailCore t, f ∈ sourceMaximalStalk G M) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ M : MaximalSpectrum G,
      ¬ IsUnit (sourceMaximalMap G M (sourceBlock t (a n) (l n))) →
        f ∈ sourceMaximalStalk G M := by
  obtain ⟨N, hN⟩ := exists_tail_source_regularity G t f hf
  refine ⟨N, fun n hn M hM => ?_⟩
  by_contra hreg
  apply hM
  unfold sourceBlock
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  by_contra hi
  apply hreg
  exact hN (a n + i) (hn.trans ((ha.id_le n).trans (Nat.le_add_right _ _))) M hi

end HereditaryAtomicity.DVRBase
