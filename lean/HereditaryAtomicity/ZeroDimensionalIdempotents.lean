import HereditaryAtomicity.PrueferBezout
import Mathlib.RingTheory.Idempotents
import Mathlib.Order.Disjointed

/-! Finite idempotent partitions for zero-dimensional rings.

This is the clopen patching input for the dimension-one Picard criterion. The ring may have nilpotents
and need not be Noetherian; the only dimension hypothesis is KrullDimLE 0. -/

noncomputable section
namespace HereditaryAtomicity
open scoped BigOperators
open TopologicalSpace Set

/-- A finite unit-ideal cover in a zero-dimensional ring admits a complete
orthogonal idempotent refinement subordinate to the original principal ideals. -/
theorem exists_completeOrthogonalIdempotents_subordinate
    {R ι : Type*} [CommRing R] [Ring.KrullDimLE 0 R] [Fintype ι]
    (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤) :
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧
      ∀ i, e i ∈ Ideal.span {a i} := by
  classical
  let U : ι → Clopens (PrimeSpectrum R) := fun i =>
    ⟨PrimeSpectrum.basicOpen (a i), isClopen_basicOpen_of_dimension_zero (a i)⟩
  obtain ⟨W, hWle, hWsup, hWdis⟩ := Fintype.exists_disjointed_le U
  choose e he hWe using fun i =>
    PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (W i).isClopen
  have heopen (i : ι) : PrimeSpectrum.basicOpen (e i) = (W i).toOpens := by
    apply Opens.ext
    exact (hWe i).symm
  have horth : OrthogonalIdempotents e := by
    refine ⟨he, fun i j hij => ?_⟩
    apply (he i).mul (he j) |>.eq_zero_of_isNilpotent
    apply (PrimeSpectrum.basicOpen_eq_bot_iff _).mp
    rw [PrimeSpectrum.basicOpen_mul, heopen, heopen]
    apply Opens.ext
    exact congrArg (fun s : Clopens (PrimeSpectrum R) => (s : Set (PrimeSpectrum R)))
      (disjoint_iff.mp (hWdis hij))
  have hsumidem : IsIdempotentElem (∑ i, e i) := by
    simpa using horth.isIdempotentElem_sum (s := Finset.univ)
  have hcover : ∀ P : PrimeSpectrum R, ∃ i, P ∈ W i := by
    have hUtop : Finset.univ.sup U = ⊤ := by
      apply SetLike.coe_injective
      have ha' := (PrimeSpectrum.iSup_basicOpen_eq_top_iff).mpr ha
      simpa [U] using congrArg (fun s : Opens (PrimeSpectrum R) => (s : Set (PrimeSpectrum R))) ha'
    have hWtop : Finset.univ.sup W = ⊤ := hWsup.trans hUtop
    intro P
    have hP : P ∈ (Finset.univ.sup W : Clopens (PrimeSpectrum R)) := by
      rw [hWtop]
      trivial
    change P ∈ (↑(Finset.univ.sup W) : Set (PrimeSpectrum R)) at hP
    change ∃ i, P ∈ (W i : Set (PrimeSpectrum R))
    simpa only [Clopens.coe_finset_sup, Finset.mem_univ, iUnion_true,
      Set.mem_iUnion] using hP
  have hsumopen : PrimeSpectrum.basicOpen (∑ i, e i) = ⊤ := by
    apply Opens.ext
    apply Set.eq_univ_of_forall
    intro P hsum
    obtain ⟨i, hi⟩ := hcover P
    have hnot : e i ∉ P.asIdeal := by
      change P ∈ (W i : Set (PrimeSpectrum R)) at hi
      rw [hWe i] at hi
      exact hi
    apply hnot
    have hm := P.asIdeal.mul_mem_left (e i) hsum
    simpa only [horth.mul_sum_of_mem (Finset.mem_univ i)] using hm
  have hcomplete : ∑ i, e i = 1 :=
    PrimeSpectrum.basicOpen_injOn_isIdempotentElem hsumidem .one
      (hsumopen.trans PrimeSpectrum.basicOpen_one.symm)
  refine ⟨e, ⟨horth, hcomplete⟩, fun i => ?_⟩
  have hle : PrimeSpectrum.basicOpen (e i) ≤ PrimeSpectrum.basicOpen (a i) := by
    rw [heopen]
    exact hWle i
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp hle
  have hm := (Ideal.span {a i}).mul_mem_left (e i) hn
  simpa only [← pow_succ', (he i).pow_succ_eq] using hm

/-- A sum equal to one gives a subordinate complete orthogonal family. -/
theorem exists_completeOrthogonalIdempotents_subordinate_of_sum_eq_one
    {R ι : Type*} [CommRing R] [Ring.KrullDimLE 0 R] [Fintype ι]
    (a : ι → R) (ha : ∑ i, a i = 1) :
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧
      ∀ i, e i ∈ Ideal.span {a i} := by
  apply exists_completeOrthogonalIdempotents_subordinate a
  rw [Ideal.eq_top_iff_one, ← ha]
  exact Submodule.sum_mem _ fun i _ => Ideal.subset_span (Set.mem_range_self i)

end HereditaryAtomicity
