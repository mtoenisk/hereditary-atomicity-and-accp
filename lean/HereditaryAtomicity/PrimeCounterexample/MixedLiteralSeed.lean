import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveSeed
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

/-! # The literal geometric polynomial seed in the common overfield -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

open MixedGeometricSeed
variable (p d : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (d+1)
local notation "U" => Ambient J Ω
local notation "S" => ring p d
local notation "G" => MixedCommonImage.Stage Ω S
local instance literalSeedAlgebra : Algebra Ω U := (constantsMap p d).toAlgebra

/-- All finite and infinite scalar specializations use this fixed embedding. -/
def fullEmbedding : MvPolynomial J Ω →ₐ[Ω] U :=
  ⟨seedMap J (RingHom.id Ω),fun _ => rfl⟩

theorem fullEmbedding_injective : Function.Injective (fullEmbedding p d) := seedMap_injective J _

theorem fullEmbedding_variable (j : J) : fullEmbedding p d (MvPolynomial.X j) = (coordinate p d j : U) :=
  (seedMap_variables J Ω (algebraMap (ZMod p) Ω) j).symm

theorem fullEmbedding_range : (fullEmbedding p d).range = G := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    apply MixedGeometricImage.seed_mem_of_coordinates S (fullEmbedding p d) _ f
    intro j
    rw [fullEmbedding_variable]
    exact (coordinate p d j).property
  · apply Algebra.adjoin_le
    rintro _ ⟨f,rfl⟩
    refine ⟨MvPolynomial.map (algebraMap (ZMod p) Ω) f,?_⟩
    simp [fullEmbedding,seedMap,MvPolynomial.map_id]

/-- The complete scalar extension of the seed is the polynomial algebra on
all of the selected coordinates, with their original ambient values. -/
def fullEquiv : MvPolynomial J Ω ≃ₐ[Ω] G :=
  (AlgEquiv.ofInjective _ (fullEmbedding_injective p d)).trans
    (Subalgebra.equivOfEq _ _ (fullEmbedding_range p d))

theorem fullEquiv_value (f : MvPolynomial J Ω) : (fullEquiv p d f : U) = fullEmbedding p d f := rfl

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
