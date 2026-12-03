import HereditaryAtomicity.DVRBase.CoefficientClientsCorrection
import HereditaryAtomicity.DVRBase.ClosedSupportLocalization
import HereditaryAtomicity.DVRBase.SourceRecurrenceBlocking

/-! Full finite-support GALL from the original chain and admissible branch. -/

noncomputable section
namespace HereditaryAtomicity.DVRBase
variable {K : Type*} [Field K]

/-- A strict chain with finite top support has a nonempty recurrent support.
The proof only uses finite support and original intrinsic nonunits. -/
theorem recurrent_support_nonempty_of_finite_top
    {A : Type*} [CommRing A] (x t : ℕ → A)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (ht : ∀ n, ¬ IsUnit (t n))
    (hfinite : Set.Finite {M : MaximalSpectrum A | x 0 ∈ M.asIdeal}) :
    Set.Nonempty {M : MaximalSpectrum A | Set.Infinite {n | t n ∈ M.asIdeal}} := by
  classical
  by_contra hne
  have hfin : ∀ M : MaximalSpectrum A, Set.Finite {n | t n ∈ M.asIdeal} := by
    intro M
    exact Set.not_infinite.mp (fun h => hne ⟨M, h⟩)
  let Top := {M : MaximalSpectrum A // x 0 ∈ M.asIdeal}
  let : Fintype Top := hfinite.fintype
  have hall : (⋃ M : Top, {n | t n ∈ M.val.asIdeal}) = (Set.univ : Set ℕ) := by
    apply Set.eq_univ_of_forall
    intro n
    obtain ⟨I, hI, hnI⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr (ht n))
    let M : MaximalSpectrum A := ⟨I, hI⟩
    have hxM : x 0 ∈ M.asIdeal := I.mem_of_dvd (sourceChain_ratio_dvd_top x t hstep n) hnI
    exact Set.mem_iUnion.mpr ⟨⟨M, hxM⟩, hnI⟩
  have hfiniteAll := Set.finite_iUnion (fun M : Top => hfin M.val)
  rw [hall] at hfiniteAll
  exact Set.infinite_univ hfiniteAll

/-- Global gluing for the finite-support source chain. Its recurrent
intersection and blocked common-support chain are built from the original
ratios. No finite character or normalization-branch count is assumed. -/
theorem gall_not_hereditarilyAtomic
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (G O₀ : Subring K) [IsFractionRing G K]
    [IsDiscreteValuationRing O₀] [Algebra.IsAlgebraic O₀ K]
    (x t : ℕ → G) (hx : ∀ n, x n ≠ 0) (ht : ∀ n, ¬ IsUnit (t n))
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hfinite : Set.Finite {M : MaximalSpectrum G | x 0 ∈ M.asIdeal})
    [Ring.KrullDimLE 1 (integralClosure
      (sourceStalkIntersection G {M | Set.Infinite {n | t n ∈ M.asIdeal}}) K)]
    (hB : IsPrueferDomain (integralClosure
      (sourceStalkIntersection G {M | Set.Infinite {n | t n ∈ M.asIdeal}}) K))
    (P : MaximalSpectrum (integralClosure
      (sourceStalkIntersection G {M | Set.Infinite {n | t n ∈ M.asIdeal}}) K))
    (hOV : O₀ ≤ (prueferMaximalValuation
      (integralClosure (sourceStalkIntersection G {M | Set.Infinite {n | t n ∈ M.asIdeal}}) K).toSubring hB P).toSubring)
    (r₀ : O₀) (hr₀ : Irreducible r₀)
    (hrV : (r₀ : K) ∈ (prueferMaximalValuation
      (integralClosure (sourceStalkIntersection G {M | Set.Infinite {n | t n ∈ M.asIdeal}}) K).toSubring hB P).nonunits) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let places : Set (MaximalSpectrum G) := {M | Set.Infinite {n | t n ∈ M.asIdeal}}
  let A := sourceStalkIntersection G places
  have hplacesFinite : places.Finite := hfinite.subset (by
    intro M hM
    obtain ⟨n, hn⟩ := hM.nonempty
    exact M.asIdeal.mem_of_dvd (sourceChain_ratio_dvd_top x t hstep n) hn)
  have hclosed : IsClosed places := hplacesFinite.isClosed
  have hne : places.Nonempty := recurrent_support_nonempty_of_finite_top x t hstep ht hfinite
  have hGA : G ≤ A := le_sourceStalkIntersection G places
  let : Ring.KrullDimLE 1 A := krullDimLE_one_of_integralClosure A K Subtype.val_injective
  obtain ⟨f, r, _, _, hblocked, hsupport⟩ := exists_sourceChain_recurrent_blocking x t hstep hfinite
    Set.univ Set.infinite_univ
  have hxJ : Subring.inclusion hGA (x (f 0)) ∈ (⊥ : Ideal A).jacobson := by
    apply sourceStalkIntersection_mem_jacobson_of_support G places hclosed hne
    intro M hM
    rw [hblocked 0]
    exact M.asIdeal.mul_mem_left _ ((hsupport 0 M).mpr hM)
  have hrJ : ∀ n, Subring.inclusion hGA (r n) ∈ (⊥ : Ideal A).jacobson := by
    intro n
    apply sourceStalkIntersection_mem_jacobson_of_support G places hclosed hne
    exact fun M hM => (hsupport n M).mpr hM
  apply not_hereditarilyAtomic_of_pruefer_datum_common_support p A G O₀ hGA hB P hOV
    r₀ hr₀ hrV (fun n => x (f n)) r (fun n => hx (f n)) hxJ hrJ hblocked places ?_ ?_
  · intro M hM z hz
    exact (Subring.mem_iInf.mp hz) ⟨M, hM⟩
  · intro n M hM
    apply (isUnit_sourceMaximalMap_iff G M (r n)).mpr
    exact fun hr => hM ((hsupport n M).mp hr)

end HereditaryAtomicity.DVRBase
