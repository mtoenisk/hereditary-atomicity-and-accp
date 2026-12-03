import HereditaryAtomicity.CharP.CofinalContradiction
import HereditaryAtomicity.CharP.PerfectFiniteCharacter

/-!
# The imperfect-field consequences of COFINAL

The hypotheses below concern the actual component classes of arbitrary clopen
neighbourhoods in the original principal maximal fibre. The nonatomic subring,
its generators and its derivation are constructed by COFINAL.
-/
noncomputable section
namespace HereditaryAtomicity.CharP
open HereditaryAtomicity.DVRBase
open scoped nonZeroDivisors Topology
variable {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]

namespace Cofinal

/-- A common positive annihilator on an arbitrary cofinal
family of actual component classes excludes hereditary atomicity when the
fraction field is imperfect. -/
theorem not_hereditarilyAtomic_of_cofinal
    (p : ℕ) [Fact p.Prime] [CharP R p]
    {a : R} (ha : a ≠ 0) (Q : MaximalSpectrum R) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (himperfect : ¬ Function.Surjective (fun x : FractionRing R => x ^ p))
    (H : ℕ) (hH : 0 < H) (F : Set (Neighborhood a Q)) (hF : IsCofinal F)
    (hkill : ∀ U ∈ F,
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H = 1) :
    ¬ Factorization.IsHereditarilyAtomic R := by
  obtain ⟨S, hS⟩ := exists_nonatomic_subring_of_cofinal p ha Q haQ hNI himperfect H hH F hF hkill
  exact fun hHA => hS (hHA S)

/-- WC1 in its full neighbourhood form: for each positive exponent there
is a neighbourhood on which every smaller component class escapes that exponent.
No countable local base or finite-character assumption is used. -/
theorem exists_unkilled_neighborhood_of_hereditarilyAtomic
    (p : ℕ) [Fact p.Prime] [CharP R p]
    {a : R} (ha : a ≠ 0) (Q : MaximalSpectrum R) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (himperfect : ¬ Function.Surjective (fun x : FractionRing R => x ^ p))
    (hHA : Factorization.IsHereditarilyAtomic R) (H : ℕ) (hH : 0 < H) :
    ∃ W : Neighborhood a Q, ∀ U : Neighborhood a Q, U.region ⊆ W.region →
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H ≠ 1 := by
  apply exists_unkilled_neighborhood_of_not_cofinal ha
  intro hF
  exact not_hereditarilyAtomic_of_cofinal p ha Q haQ hNI himperfect H hH
    {U | componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H = 1}
    hF (fun _ hU => hU) hHA

end Cofinal

/-- Bounded Picard exponent gives finite character in the
imperfect fraction-field case, with no restriction on transcendence degree. -/
theorem finite_maximal_support_of_imperfectFractionRing
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (himperfect : ¬ Function.Surjective (fun x : FractionRing R => x ^ p))
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} := by
  classical
  by_contra hinf
  obtain ⟨Q, hNI⟩ := exists_nonisolated_maximalFiber a ha hinf
  obtain ⟨H, hH, hbound⟩ := hbound
  exact Cofinal.not_hereditarilyAtomic_of_cofinal p ha Q.val Q.property hNI himperfect
    H hH Set.univ (fun W => ⟨W, Set.mem_univ W, Set.Subset.rfl⟩)
    (fun U _ => hbound (componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩)) hHA

end HereditaryAtomicity.CharP
