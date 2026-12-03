import HereditaryAtomicity.DVRBase.ClopenComponents
import Mathlib.Topology.Compactness.Compact

/-!
# Nonisolated points in infinite principal maximal fibres

A nonzero element in a domain of dimension at most one has a compact maximal
fibre. If the fibre is infinite, one point has nontrivial punctured
neighbourhoods. Source-element avoidance neighbourhoods give the literal
maximal-ideal condition used by the Frobenius-root construction.
-/
noncomputable section
namespace HereditaryAtomicity.DVRBase
open Filter Set
open scoped Topology
variable {D : Type*} [CommRing D] [IsDomain D] [Ring.KrullDimLE 1 D]

/-- An infinite nonzero principal maximal fibre contains a point with a
nontrivial punctured neighbourhood filter. -/
theorem exists_nonisolated_maximalFiber (a : D) (ha : a ≠ 0)
    (hinf : Set.Infinite {M : MaximalSpectrum D | a ∈ M.asIdeal}) :
    ∃ Q : MaximalFiber a, (𝓝[≠] Q).NeBot := by
  let : CompactSpace (MaximalFiber a) := compactSpace_maximalFiber a ha
  let : Infinite (MaximalFiber a) := hinf.to_subtype
  exact exists_nhds_ne_neBot (MaximalFiber a)

/-- Every source-element avoidance neighbourhood of a nonisolated fibre
point contains a different maximal ideal in that same fibre. -/
theorem nonisolated_maximalFiber_avoid {a : D} (ha : a ≠ 0)
    (Q : MaximalFiber a) (hQ : (𝓝[≠] Q).NeBot)
    (T : D) (hT : T ∉ Q.val.asIdeal) :
    ∃ M : MaximalFiber a, M ≠ Q ∧ T ∉ M.val.asIdeal := by
  let := hQ
  have hU : {M : MaximalFiber a | T ∉ M.val.asIdeal} ∈ 𝓝[≠] Q :=
    mem_nhdsWithin_of_mem_nhds ((isClopen_fiber_support a ha T).compl.isOpen.mem_nhds hT)
  obtain ⟨M, hMT, hMQ⟩ := Filter.nonempty_of_mem (inter_mem hU self_mem_nhdsWithin)
  exact ⟨M, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hMQ, hMT⟩

/-- Infinite support of a nonzero source element supplies the exact
nonisolated maximal-spectrum condition, without finite character. -/
theorem exists_nonisolated_maximalSpectrum (a : D) (ha : a ≠ 0)
    (hinf : Set.Infinite {M : MaximalSpectrum D | a ∈ M.asIdeal}) :
    ∃ Q : MaximalSpectrum D, a ∈ Q.asIdeal ∧
      ∀ T : D, T ∉ Q.asIdeal →
        ∃ M : MaximalSpectrum D, M ≠ Q ∧ a ∈ M.asIdeal ∧ T ∉ M.asIdeal := by
  obtain ⟨Q, hQ⟩ := exists_nonisolated_maximalFiber a ha hinf
  refine ⟨Q.val, Q.property, ?_⟩
  intro T hT
  obtain ⟨M, hMQ, hMT⟩ := nonisolated_maximalFiber_avoid ha Q hQ T hT
  exact ⟨M.val, fun h => hMQ (Subtype.ext h), M.property, hMT⟩

/-- Ideal-valued form consumed by the Frobenius-root non-HA criterion. -/
theorem exists_nonisolated_maximalIdeal (a : D) (ha : a ≠ 0)
    (hinf : Set.Infinite {M : MaximalSpectrum D | a ∈ M.asIdeal}) :
    ∃ Q : Ideal D, Q.IsMaximal ∧ a ∈ Q ∧
      ∀ T : D, T ∉ Q →
        ∃ M : Ideal D, M.IsMaximal ∧ M ≠ Q ∧ a ∈ M ∧ T ∉ M := by
  obtain ⟨Q, haQ, hQ⟩ := exists_nonisolated_maximalSpectrum a ha hinf
  refine ⟨Q.asIdeal, Q.isMaximal, haQ, ?_⟩
  intro T hT
  obtain ⟨M, hMQ, haM, hTM⟩ := hQ T hT
  exact ⟨M.asIdeal, M.isMaximal, fun h => hMQ (MaximalSpectrum.ext h), haM, hTM⟩

end HereditaryAtomicity.DVRBase
