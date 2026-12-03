import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedLiteralSeed
import HereditaryAtomicity.PrimeCounterexample.MixedPolynomialProjection
import HereditaryAtomicity.PrimeCounterexample.MixedCommonSeedBoundary

/-! # Geometric initialization of the adaptive positive-dimensional tower -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

open MixedGeometricSeed MixedOrdinarySuccessor MixedDivisorDegree
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (s+1)
local notation "U" => Ambient J Ω
local notation "S₀" => Seed J Ω
local notation "Aₚ" => ring p s
local notation "Z" => start p s
local notation "G" => MixedCommonImage.Stage Ω Aₚ
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

def geometrySeed : FixedSeed p Aₚ s where
  embedding := fullEmbedding p s
  injective := fullEmbedding_injective p s
  coordinate_mem j := (fullEmbedding_variable p s j).symm ▸ (coordinate p s j).property

private theorem separableSeedImage {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra R B] [FaithfulSMul R B] (e : R ≃ₐ[R] B) :
    Algebra.IsSeparable (FractionRing R) (FractionRing B) :=
  AlgEquiv.Algebra.isSeparable (IsFractionRing.fieldEquivOfAlgEquiv
    (FractionRing R) (FractionRing R) (FractionRing B) e)

/-- The literal starting ring is smooth and normal, finite flat over its
fixed polynomial seed, with one normalized boundary and strictly polar endpoint. -/
def initialWitness : (geometrySeed p s).Witness Z (retained p s) := by
  let F := geometrySeed p s
  letI : Algebra S₀ G := F.algebra Z
  letI : FaithfulSMul S₀ G := F.faithful Z
  letI : IsScalarTower Ω S₀ G := F.tower Z
  let E : S₀ ≃ₐ[Ω] G := fullEquiv p s
  let e : S₀ ≃ₐ[S₀] G := AlgEquiv.ofRingEquiv (R := S₀) (f := E.toRingEquiv) (by
    intro x
    apply Subtype.ext
    exact fullEquiv_value p s x)
  letI normal : IsIntegrallyClosed G := IsIntegrallyClosed.of_equiv E.toRingEquiv
  letI finite : Module.Finite S₀ G := Module.Finite.equiv e.toLinearEquiv
  letI free : Module.Free S₀ G := Module.Free.of_equiv e.toLinearEquiv
  letI : Algebra (FractionRing S₀) (FractionRing G) := FixedSeed.fractionAlgebra S₀ G
  letI sep : Algebra.IsSeparable (FractionRing S₀) (FractionRing G) := separableSeedImage e
  let bound := MixedCommonBoundary.seed_image_boundary e
  let q := bound.choose
  have hq := bound.choose_spec.1
  have hpos := bound.choose_spec.2
  have hep : e (MvPolynomial.X 0) = geometricEndpoint Z := by
    apply Subtype.ext
    exact fullEmbedding_variable p s 0
  have pos := (hpos 0 0).2
  simp only [map_zero,sub_zero,hep] at pos
  have hproj : Module.Finite (Algebra.adjoin (ZMod p)
      (insert (coordinate p s 0) (Set.range (retained p s)))) Aₚ := by
    have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := Aₚ) (Subsingleton.elim _ _)
    let : Algebra.FiniteType (ZMod p) Aₚ := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
    exact Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨coordinate_projection p s,
      Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) _ _⟩
  letI := F.algebra Z
  letI := F.faithful Z
  letI := F.tower Z
  exact ⟨⟨rfl,normal,finite,(inferInstance : Module.Flat S₀ G),free,sep,
    Data.smooth_height_one_of_equiv E (fun _ _ => inferInstance),hproj⟩,q,hq,pos⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev geometrySeed (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.geometrySeed p (s+1) hp

abbrev initialWitness (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.initialWitness p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
