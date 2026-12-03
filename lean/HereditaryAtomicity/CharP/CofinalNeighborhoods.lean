import HereditaryAtomicity.NonisolatedFiber

/-!
# Arbitrary cofinal families of clopen fibre neighbourhoods

The family is indexed by its actual clopen neighbourhoods, with no countability
assumption. Cofinality is preserved by restriction below a neighbourhood and
supplies directed shrinking. At a nonisolated point, it supplies nested members
with a nonempty annulus inside any prescribed source-element avoidance set.
-/
noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal
open HereditaryAtomicity.DVRBase Filter Set
open scoped Topology
variable {R : Type*} [CommRing R]

/-- A clopen neighbourhood in the actual principal maximal fibre. -/
structure Neighborhood (a : R) (Q : MaximalSpectrum R) where
  region : Set (MaximalSpectrum R)
  clopen : IsClopenInFiber a region
  mem : Q ∈ region

namespace Neighborhood
variable {a : R} {Q : MaximalSpectrum R}

@[ext] theorem ext {U V : Neighborhood a Q} (h : U.region = V.region) : U = V := by
  cases U
  cases V
  cases h
  rfl

instance instSetLike : SetLike (Neighborhood a Q) (MaximalSpectrum R) where
  coe U := U.region
  coe_injective _ _ h := ext h

/-- Intersections are again clopen neighbourhoods of the same point. -/
def inter (U V : Neighborhood a Q) : Neighborhood a Q where
  region := U.region ∩ V.region
  clopen := ⟨fun _ h => U.clopen.1 h.1, by
    simpa only [Set.preimage_inter] using U.clopen.2.inter V.clopen.2⟩
  mem := ⟨U.mem, V.mem⟩

/-- The full principal fibre is a neighbourhood of each of its points. -/
def whole (haQ : a ∈ Q.asIdeal) : Neighborhood a Q where
  region := {M | a ∈ M.asIdeal}
  clopen := IsClopenInFiber.fiber a
  mem := haQ

/-- Intersect with the basic open set on which a source element is a unit. -/
def avoid [IsDomain R] [Ring.KrullDimLE 1 R] (ha : a ≠ 0)
    (U : Neighborhood a Q) (s : R) (hs : s ∉ Q.asIdeal) : Neighborhood a Q where
  region := U.region ∩ {M | s ∉ M.asIdeal}
  clopen := U.clopen.inter_avoid ha s
  mem := ⟨U.mem, hs⟩

end Neighborhood

/-- Every actual clopen neighbourhood contains a member of the family. -/
def IsCofinal {a : R} {Q : MaximalSpectrum R} (F : Set (Neighborhood a Q)) : Prop :=
  ∀ W : Neighborhood a Q, ∃ U ∈ F, U.region ⊆ W.region

/-- Restrict an arbitrary family to members below a fixed neighbourhood. -/
def restrictFamily {a : R} {Q : MaximalSpectrum R}
    (F : Set (Neighborhood a Q)) (U₀ : Neighborhood a Q) : Set (Neighborhood a Q) :=
  {U | U ∈ F ∧ U.region ⊆ U₀.region}

namespace IsCofinal
variable {a : R} {Q : MaximalSpectrum R} {F : Set (Neighborhood a Q)}

/-- A cofinal family is nonempty whenever its centre belongs to the fibre. -/
theorem nonempty (hF : IsCofinal F) (haQ : a ∈ Q.asIdeal) : F.Nonempty := by
  obtain ⟨U, hU, _⟩ := hF (Neighborhood.whole haQ)
  exact ⟨U, hU⟩

/-- Cofinality supplies a common refinement, even for neighbourhoods outside
of the family. -/
theorem exists_common_refinement (hF : IsCofinal F) (U V : Neighborhood a Q) :
    ∃ W ∈ F, W.region ⊆ U.region ∧ W.region ⊆ V.region := by
  obtain ⟨W, hW, hWV⟩ := hF (U.inter V)
  exact ⟨W, hW, fun _ h => (hWV h).1, fun _ h => (hWV h).2⟩

/-- The family is directed by shrinking, with its actual subset relation. -/
theorem directedOn (hF : IsCofinal F) :
    DirectedOn (fun U V : Neighborhood a Q => V.region ⊆ U.region) F := by
  intro U _ V _
  exact hF.exists_common_refinement U V

/-- Passing below a fixed neighbourhood preserves cofinality. -/
theorem restrict (hF : IsCofinal F) (U₀ : Neighborhood a Q) :
    IsCofinal (restrictFamily F U₀) := by
  intro W
  obtain ⟨U, hUF, hUW, hU₀⟩ := hF.exists_common_refinement W U₀
  exact ⟨U, ⟨hUF, hU₀⟩, hUW⟩

end IsCofinal

/-- A nonisolated point has another fibre point in every clopen neighbourhood. -/
theorem exists_other_mem_neighborhood {a : R} {Q : MaximalSpectrum R}
    (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (U : Neighborhood a Q) :
    ∃ P : MaximalSpectrum R, P ∈ U.region ∧ P ≠ Q := by
  let q : MaximalFiber a := ⟨Q, haQ⟩
  let := hNI
  have hU : (Subtype.val ⁻¹' U.region : Set (MaximalFiber a)) ∈ 𝓝[≠] q :=
    mem_nhdsWithin_of_mem_nhds (U.clopen.2.isOpen.mem_nhds U.mem)
  obtain ⟨P, hPU, hPQ⟩ := Filter.nonempty_of_mem (inter_mem hU self_mem_nhdsWithin)
  refine ⟨P.val, hPU, ?_⟩
  intro h
  exact hPQ (Set.mem_singleton_iff.mpr (Subtype.ext h))

/-- Distinct maximal ideals can be separated by a source element belonging
to the first and avoiding the second. -/
theorem exists_mem_avoid_of_ne (P Q : MaximalSpectrum R) (hPQ : P ≠ Q) :
    ∃ t : R, t ∈ P.asIdeal ∧ t ∉ Q.asIdeal := by
  by_contra h
  push Not at h
  exact hPQ (MaximalSpectrum.ext (P.isMaximal.eq_of_le Q.isMaximal.ne_top h))

variable [IsDomain R] [Ring.KrullDimLE 1 R]

/-- Cofinality and nonisolation produce a nonempty annulus inside any
prescribed neighbourhood and source-element avoidance set. -/
theorem exists_annulus {a : R} {Q : MaximalSpectrum R}
    (ha : a ≠ 0) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    {F : Set (Neighborhood a Q)} (hF : IsCofinal F)
    (L : Neighborhood a Q) (s : R) (hs : s ∉ Q.asIdeal) :
    ∃ V ∈ F, ∃ Z ∈ F,
      Z.region ⊆ V.region ∧
      V.region ⊆ L.region ∩ {M | s ∉ M.asIdeal} ∧
      (V.region \ Z.region).Nonempty := by
  obtain ⟨V, hVF, hVL⟩ := hF (L.avoid ha s hs)
  obtain ⟨P, hPV, hPQ⟩ := exists_other_mem_neighborhood haQ hNI V
  obtain ⟨t, htP, htQ⟩ := exists_mem_avoid_of_ne P Q hPQ
  obtain ⟨Z, hZF, hZV⟩ := hF (V.avoid ha t htQ)
  refine ⟨V, hVF, Z, hZF, fun _ h => (hZV h).1, hVL, P, hPV, ?_⟩
  intro hPZ
  exact (hZV hPZ).2 htP

/-- The same annulus construction for any cofinal indexed neighbourhood
family, without passing to a sequence or choosing an ordering. -/
theorem exists_annulus_indexed {a : R} {Q : MaximalSpectrum R}
    (ha : a ≠ 0) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    {ι : Type*} (N : ι → Neighborhood a Q)
    (hcofinal : ∀ W : Neighborhood a Q, ∃ i, (N i).region ⊆ W.region)
    (L : Neighborhood a Q) (s : R) (hs : s ∉ Q.asIdeal) :
    ∃ V Z : ι, (N Z).region ⊆ (N V).region ∧
      (N V).region ⊆ L.region ∩ {M | s ∉ M.asIdeal} ∧
      ((N V).region \ (N Z).region).Nonempty := by
  have hF : IsCofinal (Set.range N) := by
    intro W
    obtain ⟨i, hi⟩ := hcofinal W
    exact ⟨N i, Set.mem_range_self i, hi⟩
  obtain ⟨V, ⟨v, rfl⟩, Z, ⟨z, rfl⟩, hZV, hVL, hne⟩ :=
    exists_annulus ha haQ hNI hF L s hs
  exact ⟨v, z, hZV, hVL, hne⟩

end HereditaryAtomicity.CharP.Cofinal
