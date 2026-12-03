import HereditaryAtomicity.DVRBase.ClopenComponents
import HereditaryAtomicity.DVRBase.IntersectionSupportedChain

/-!
# Shrinking source neighborhoods for local chain elements

Every nonzero nonunit in a maximal stalk is represented by a source numerator
in that maximal ideal and a source denominator outside it. Intersecting their
support and avoidance loci gives the neighborhoods used for local chain extraction.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
variable {K : Type*} [Field K]

/-- A local nonunit has an actual numerator in the center and denominator
outside it, with a literal quotient equality in the ambient field. -/
theorem exists_fraction_of_nonunit_sourceStalk
    (D : Subring K) [IsFractionRing D K] (M : MaximalSpectrum D)
    (x : sourceMaximalStalk D M) (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ∃ a s : D, a ≠ 0 ∧ a ∈ M.asIdeal ∧ s ∉ M.asIdeal ∧
      (x : K) = (a : K) / (s : K) := by
  obtain ⟨a, s, hs, heq⟩ := x.property
  have hs0 : (s : K) ≠ 0 := by
    intro hz
    have he : s = 0 := Subtype.ext hz
    exact hs (he ▸ M.asIdeal.zero_mem)
  have heq' : (x : K) = (a : K) / (s : K) := by
    change (x : K) = (a : K) * (s : K)⁻¹ at heq
    simpa only [div_eq_mul_inv] using heq
  have ha0 : a ≠ 0 := by
    intro hz
    apply hx0
    apply Subtype.ext
    simpa [hz] using heq'
  have hsu := (isUnit_sourceMaximalMap_iff D M s).mpr hs
  have hm : x * sourceMaximalMap D M s = sourceMaximalMap D M a := by
    apply Subtype.ext
    change (x : K) * (s : K) = (a : K)
    rw [heq', div_mul_cancel₀ _ hs0]
  have haM : a ∈ M.asIdeal := by
    by_contra ha
    have hu := (isUnit_sourceMaximalMap_iff D M a).mpr ha
    rw [← hm] at hu
    exact hx (isUnit_of_mul_isUnit_left hu)
  exact ⟨a, s, ha0, haM, hs, heq'⟩

/-- The same source numerator and denominator represent a nonunit at every
place containing the numerator and avoiding the denominator. -/
theorem source_fraction_nonunit_at_support
    (D : Subring K) [IsFractionRing D K] (Q : MaximalSpectrum D)
    (a s : D) (ha : a ∈ Q.asIdeal) (hs : s ∉ Q.asIdeal) :
    ∃ x : sourceMaximalStalk D Q, (x : K) = (a : K) / (s : K) ∧ ¬ IsUnit x := by
  have hsu := (isUnit_sourceMaximalMap_iff D Q s).mpr hs
  let x := sourceMaximalMap D Q a * (hsu.unit⁻¹ : (sourceMaximalStalk D Q)ˣ)
  have hm : x * sourceMaximalMap D Q s = sourceMaximalMap D Q a := by
    dsimp [x]
    rw [mul_assoc, hsu.val_inv_mul, mul_one]
  have hs0 : (s : K) ≠ 0 := by
    intro hz
    have he : s = 0 := Subtype.ext hz
    exact hs (he ▸ Q.asIdeal.zero_mem)
  have heq : (x : K) = (a : K) / (s : K) := by
    apply (eq_div_iff hs0).mpr
    exact congrArg (sourceMaximalStalk D Q).subtype hm
  refine ⟨x, heq, ?_⟩
  intro hu
  have hua : IsUnit (sourceMaximalMap D Q a) := hm ▸ hu.mul hsu
  exact ((isUnit_sourceMaximalMap_iff D Q a).mp hua) ha

variable {D : Type*} [CommRing D] [IsDomain D] [Ring.KrullDimLE 1 D]

/-- The explicit nested neighborhoods in LOC, indexed so endpoint n is
supported on U n and ratio n on U n. -/
def localChainNeighborhoods (π : D) (a s b t : ℕ → D) : ℕ → Set (MaximalSpectrum D)
  | 0 => {Q | π ∈ Q.asIdeal}
  | n + 1 => localChainNeighborhoods π a s b t n ∩ {Q | a n ∈ Q.asIdeal} ∩
      {Q | b n ∈ Q.asIdeal} ∩ {Q | s n ∉ Q.asIdeal} ∩ {Q | t n ∉ Q.asIdeal}

omit [IsDomain D] [Ring.KrullDimLE 1 D] in
theorem localChainNeighborhoods_succ_subset (π : D) (a s b t : ℕ → D) (n : ℕ) :
    localChainNeighborhoods π a s b t (n + 1) ⊆ localChainNeighborhoods π a s b t n :=
  fun _ h => h.1.1.1.1

omit [IsDomain D] [Ring.KrullDimLE 1 D] in
theorem localChainNeighborhoods_antitone (π : D) (a s b t : ℕ → D) :
    Antitone (localChainNeighborhoods π a s b t) :=
  antitone_nat_of_succ_le (localChainNeighborhoods_succ_subset π a s b t)

theorem localChainNeighborhoods_clopen (π : D) (hπ : π ≠ 0) (a s b t : ℕ → D) :
    ∀ n, IsClopenInFiber π (localChainNeighborhoods π a s b t n)
  | 0 => IsClopenInFiber.fiber π
  | n + 1 =>
    ((((localChainNeighborhoods_clopen π hπ a s b t n).inter_support hπ (a n)).inter_support
      hπ (b n)).inter_avoid hπ (s n)).inter_avoid hπ (t n)

omit [IsDomain D] [Ring.KrullDimLE 1 D] in
theorem mem_localChainNeighborhoods (π : D) (a s b t : ℕ → D)
    (M : MaximalSpectrum D) (hπ : π ∈ M.asIdeal)
    (ha : ∀ n, a n ∈ M.asIdeal) (hb : ∀ n, b n ∈ M.asIdeal)
    (hs : ∀ n, s n ∉ M.asIdeal) (ht : ∀ n, t n ∉ M.asIdeal) :
    ∀ n, M ∈ localChainNeighborhoods π a s b t n
  | 0 => hπ
  | n + 1 => ⟨⟨⟨⟨mem_localChainNeighborhoods π a s b t M hπ ha hb hs ht n,
      ha n⟩, hb n⟩, hs n⟩, ht n⟩

end HereditaryAtomicity.DVRBase
