import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-! Compactness of the actual maximal spectrum, with no dimension hypothesis. -/

namespace HereditaryAtomicity

open Set

/-- The maximal spectrum of any commutative ring is quasicompact.
An open cover extends to the prime spectrum, since every prime specializes
to a maximal ideal and open sets are stable under generalization. -/
theorem compactSpace_maximalSpectrum (R : Type*) [CommRing R] :
    CompactSpace (MaximalSpectrum R) := by
  classical
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro ι U hU hcover
  have hext (i : ι) : ∃ V : Set (PrimeSpectrum R),
      IsOpen V ∧ MaximalSpectrum.toPrimeSpectrum ⁻¹' V = U i :=
    isOpen_induced_iff.mp (hU i)
  choose V hV heq using hext
  have hcover' : (Set.univ : Set (PrimeSpectrum R)) ⊆ ⋃ i, V i := by
    intro P _
    obtain ⟨M, hM, hPM⟩ := P.asIdeal.exists_le_maximal P.isPrime.ne_top
    let Q : MaximalSpectrum R := ⟨M, hM⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ Q))
    have hQi : Q.toPrimeSpectrum ∈ V i := by
      change Q ∈ MaximalSpectrum.toPrimeSpectrum ⁻¹' V i
      rwa [heq i]
    have hPQ : P ≤ Q.toPrimeSpectrum := hPM
    exact Set.mem_iUnion.mpr ⟨i,
      ((PrimeSpectrum.le_iff_specializes _ _).mp hPQ).mem_open (hV i) hQi⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV hcover'
  refine ⟨s, ?_⟩
  intro Q _
  obtain ⟨i, hi, hQi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ Q.toPrimeSpectrum))
  refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
  rw [← heq i]
  exact hQi

/-- Every actual maximal zero locus is compact, without a nonzero,
dimension, domain or finite-character assumption. -/
theorem isCompact_maximalZeroLocus (R : Type*) [CommRing R] (s : Set R) :
    IsCompact {P : MaximalSpectrum R | s ⊆ P.asIdeal} := by
  let : CompactSpace (MaximalSpectrum R) := compactSpace_maximalSpectrum R
  exact ((PrimeSpectrum.isClosed_zeroLocus s).preimage
    MaximalSpectrum.toPrimeSpectrum_continuous).isCompact

end HereditaryAtomicity
