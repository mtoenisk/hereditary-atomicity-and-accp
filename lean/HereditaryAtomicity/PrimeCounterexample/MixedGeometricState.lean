import HereditaryAtomicity.PrimeCounterexample.MixedGeometricData
import HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSize
import Mathlib.RingTheory.Flat.Stability

/-! # Inductive geometry of the literal one-endpoint stage over a fixed seed -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped MixedPrimeAlgebra nonZeroDivisors
open MixedDivisorDegree MixedPrincipalSize MixedRoundPreparation IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {s i : ℕ}
local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω

/-- The polynomial seed in the ambient field and its arithmetic variables. -/
structure FixedSeed (p : ℕ) [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    (S : Subring U) (s : ℕ) where
  embedding : MvPolynomial (Fin (s+1)) (ConstantClosure p) →ₐ[ConstantClosure p] U
  injective : Function.Injective embedding
  coordinate_mem : ∀ j, embedding (MvPolynomial.X j) ∈ S

namespace FixedSeed

/-- The fraction action on a faithful algebra, constructed before specializing
to a literal subring to avoid competing scalar actions on the ambient field. -/
noncomputable abbrev fractionAlgebra (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [FaithfulSMul R A] : Algebra (FractionRing R) (FractionRing A) := by
  have : FaithfulSMul R (FractionRing A) := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq R A (FractionRing A)]
    exact (IsFractionRing.injective A _).comp (FaithfulSMul.algebraMap_injective R A))
  exact FractionRing.liftAlgebra R (FractionRing A)

attribute [local instance 2100] fractionAlgebra

variable (F : FixedSeed p S s) (Z : State p S i)
local notation "G" => MixedCommonImage.Stage Ω Z.A

def polynomialMap : S₀ →ₐ[Ω] G :=
  F.embedding.codRestrict G (MixedGeometricImage.seed_mem_of_coordinates Z.A F.embedding
    (fun j => Z.inc (F.coordinate_mem j)))

@[instance_reducible] def algebra : Algebra S₀ G := (F.polynomialMap Z).toRingHom.toAlgebra

theorem faithful :
    letI := F.algebra Z
    FaithfulSMul S₀ G := by
  let := F.algebra Z
  exact (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ h =>
    F.injective (congrArg Subtype.val h)

theorem tower :
    letI := F.algebra Z
    IsScalarTower Ω S₀ G := by
  let := F.algebra Z
  exact IsScalarTower.of_algebraMap_eq (fun c => ((F.polynomialMap Z).commutes c).symm)

variable [CharP U p] [Algebra (ZMod p) U] (u : Fin s → S)

variable [Algebra (Seed (Fin (s+1)) (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.A)]
  [FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.A)]
  [IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p))
    (MixedCommonImage.Stage (ConstantClosure p) Z.A)]

/-- The affine and projection parts of the induction. The coefficient ring
of the fixed projection is the same polynomial ring at every round. -/
structure Affine : Type where
  fixed_compat : algebraMap S₀ G = (F.polynomialMap Z).toRingHom
  normal : IsIntegrallyClosed G
  finite : Module.Finite S₀ G
  flat : Module.Flat S₀ G
  free : Module.Free S₀ G
  separable :
    letI := fractionAlgebra S₀ G
    Algebra.IsSeparable (FractionRing S₀) (FractionRing G)
  smooth : ∀ q : PrimeSpectrum G, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω q.asIdeal
  projection : Module.Finite (Algebra.adjoin (ZMod p)
    (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u)))) Z.A

namespace Affine

variable (v : F.Affine Z u)
omit [Algebra (ZMod p) U] in
include v in
theorem finitePresentation : Algebra.FinitePresentation Ω G := by
  let := v.finite
  exact (Algebra.FinitePresentation.of_finiteType (R := Ω) (A := G)).mp
    (Algebra.FiniteType.trans (R := Ω) (S := S₀) (A := G) inferInstance inferInstance)

include v in
theorem projection_geometric : Module.Finite (Algebra.adjoin Ω
    (insert (geometricEndpoint Z) (Set.range (geometricRetained Z u)))) G := by
  let := Affine.finitePresentation F Z u v
  have := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := Z.A) (A := U) (Subsingleton.elim _ _)
  have := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := Ω) (A := U) (Subsingleton.elim _ _)
  have h := MixedMovingProjection.geometric_finite (k := ZMod p) (l := Ω) Z.A
    (insert Z.endpoint (Set.range (Subring.inclusion Z.inc ∘ u))) v.projection
  rw [Set.image_insert_eq,← Set.range_comp] at h
  exact h

omit [IsScalarTower Ω S₀ G] in
include v in
theorem generatorBound (T : Tags Z.A) :
    ∃ d : ℕ, ∀ (W : ValuationSubring U) (j : ℕ), j ∈ T.slots →
      W.valuation (T.a j : U) ≤ max (W.valuation (Z.endpoint : U))
        (MixedProjection.transverseMaximum W.valuation (fun l => (u l : U))) ^ d := by
  let := v.projection
  exact exists_tag_degree (Z := Z) (u := u) T inferInstance

end Affine

/-- The unique absolute boundary is normalized against the fixed seed.
The endpoint is strictly polar at that same prime. -/
structure Geometry : Type extends toAffine : F.Affine Z u where
  boundary :
    letI := toAffine.normal
    letI := toAffine.finite
    letI := toAffine.separable
    ∃ q : BoundaryFibre (ι := Fin (s+1)) (k := Ω) G, (∀ t, t = q) ∧ 0 < boundaryPole G q (geometricEndpoint Z)

/-- The state predicate uses exactly the polynomial map obtained by restriction
of the fixed ambient embedding. -/
abbrev Witness (F : FixedSeed p S s) {j : ℕ} (Z : State p S j) (u : Fin s → S) : Type :=
  letI := F.algebra Z
  letI := F.faithful Z
  letI := F.tower Z
  F.Geometry Z u

end FixedSeed

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
