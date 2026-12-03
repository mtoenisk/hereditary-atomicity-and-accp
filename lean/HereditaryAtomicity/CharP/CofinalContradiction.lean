import HereditaryAtomicity.CharP.CofinalContradictionCore
import HereditaryAtomicity.CharP.CofinalAlgebraDerivation
import HereditaryAtomicity.CharP.CofinalDerivationSource

/-!
# COFINAL: an actual nonatomic source subring

Cofinal component escape follows from its original geometric hypotheses. Actual
component generators, a source element outside the pth powers, the directed
union of polynomial stages, and its Euler derivation are all constructed.
The index family remains arbitrary; no sequence or countable base is chosen.
-/

noncomputable section
open scoped Topology nonZeroDivisors
namespace HereditaryAtomicity.CharP.Cofinal
open HereditaryAtomicity.DVRBase

universe u
variable {R : Type u} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    {a : R} (ha : a ≠ 0) {Q : MaximalSpectrum R} {H : ℕ}

local instance : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p

namespace ComponentSystem

/-- The canonical Euler derivation discharges every algebraic hypothesis of
the fixed-top contradiction for the actual component family. -/
theorem top_not_hasAtomicFactorization
    (C : ComponentSystem R a ha Q H) (hH : 0 < H) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (π : R) (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p) :
    ¬ Factorization.HasAtomicFactorization
      (⟨generator R p π (C.y C.top) (C.y C.top),
        generator_mem_sourceRing R p π (C.y C.top) C.y C.top⟩ :
        sourceRing R p π (C.y C.top) C.y) := by
  let : Nonempty C.Index := ⟨C.top⟩
  have hπ0 : π ≠ 0 := by
    intro hz
    exact hπ (by simpa only [hz, map_zero] using (pthPowers (FractionRing R) p).zero_mem)
  let hdir := C.directed_divisibility ha hH
  apply top_not_hasAtomicFactorization_of_derivation p ha C hH haQ hNI π hπ0
    (unionDerivation R p π (C.y C.top) C.y hdir hπ)
  · intro c hc
    exact unionDerivation_constant R p π (C.y C.top) C.y hdir hπ ⟨c, hc⟩
  · exact unionDerivation_stage_element R p π (C.y C.top) C.y hdir hπ
  · exact unionDerivation_generator R p π (C.y C.top) C.y hdir hπ C.top

/-- Imperfection supplies the actual source coordinate; the resulting
directed union is a nonatomic unital subring of the original domain. -/
theorem exists_nonatomic_subring
    (C : ComponentSystem R a ha Q H) (hH : 0 < H) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (himperfect : ¬ Function.Surjective (fun x : FractionRing R => x ^ p)) :
    ∃ S : Subring R, ¬ Factorization.IsAtomicDomain S := by
  obtain ⟨π, hπ0, _, hπ⟩ := exists_nonzero_dvd_not_mem_pthPowers p
    (C.y C.top) (C.y_ne_zero C.top) himperfect
  refine ⟨sourceRing R p π (C.y C.top) C.y, ?_⟩
  intro hS
  apply C.top_not_hasAtomicFactorization p ha hH haQ hNI π hπ
  apply hS
  intro hz
  have hzR := congrArg Subtype.val hz
  exact (mul_ne_zero (mul_ne_zero hπ0 (pow_ne_zero p (C.y_ne_zero C.top)))
    (pow_ne_zero p (C.y_ne_zero C.top))) hzR

end ComponentSystem

/-- **Cofinal component escape.** A cofinal family of actual component classes killed
by one positive exponent at a nonisolated point produces a nonatomic subring.
The domain may have arbitrary imperfect fraction field and arbitrary cofinal
neighborhood character. -/
theorem exists_nonatomic_subring_of_cofinal
    (Q : MaximalSpectrum R) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (himperfect : ¬ Function.Surjective (fun x : FractionRing R => x ^ p))
    (H : ℕ) (hH : 0 < H) (F : Set (Neighborhood a Q)) (hF : IsCofinal F)
    (hkill : ∀ U ∈ F,
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H = 1) :
    ∃ S : Subring R, ¬ Factorization.IsAtomicDomain S := by
  obtain ⟨C⟩ := exists_componentSystem ha haQ F hF hkill
  exact C.exists_nonatomic_subring p ha hH haQ hNI himperfect

end HereditaryAtomicity.CharP.Cofinal
