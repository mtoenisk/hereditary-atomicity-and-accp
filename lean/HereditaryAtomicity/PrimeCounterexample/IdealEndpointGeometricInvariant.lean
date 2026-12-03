import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPolicyPrefix
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState

/-! # Geometric induction data for a marked arithmetic state -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedPrincipalSize MixedDivisorDegree
open scoped MixedPrimeAlgebra

variable {p ℓ s i : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U}
    (Z : Stage p S ℓ i) (u : Fin s → S) (I : Ideal S)
    (ι : Type) [Finite ι] [Nonempty ι]
local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "R₀" => Seed ι Ω₀

variable [Algebra (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
  [FaithfulSMul (Seed ι (ConstantClosure p)) (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)]
attribute [local instance 2100] FixedSeed.fractionAlgebra

/-- The fixed projection may have a nonfree affine module after an ordinary
marked step. Its finite flatness, smoothness in codimension one, and the
positive pole of the remaining endpoint suffice for the next selection.
The index type of the projection also allows a single variable. -/
structure Stage.Geometry : Type where
  normal : IsIntegrallyClosed G
  finite : Module.Finite R₀ G
  flat : Module.Flat R₀ G
  separable : Algebra.IsSeparable (FractionRing R₀) (FractionRing G)
  smooth : ∀ P : PrimeSpectrum G, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω₀ P.asIdeal
  integral : Z.base.geometricallyIntegral
  projection : MixedAdaptiveTower.Run.EndpointProjection Z.base u
  fixed : ((Z.fixedIdeal I).map (MixedCommonImage.oldMap Ω₀ Z.base.A)).IsRadical
  residual : (Z.J.map (MixedCommonImage.oldMap Ω₀ Z.base.A)).IsRadical
  markedPrefix : ∃ z : Z.base.A, z ≠ 0 ∧ Z.fixedIdeal I = Ideal.span {z}*Z.J
  boundary :
    letI := normal
    letI := finite
    letI := separable
    ∃ Q : BoundaryFibre (ι := ι) (k := Ω₀) G, (∀ t, t=Q) ∧
      0 < boundaryPole G Q (MixedCommonImage.oldMap Ω₀ Z.base.A Z.base.endpoint)

namespace Stage.Geometry

variable (v : Z.Geometry u I ι)

omit [Algebra (ZMod p) U] in
include v in
theorem finitePresentation [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p))
    (MixedCommonImage.Stage (ConstantClosure p) Z.base.A)] : Algebra.FinitePresentation Ω₀ G := by
  let := v.finite
  exact (Algebra.FinitePresentation.of_finiteType (R := Ω₀) (A := G)).mp
    (Algebra.FiniteType.trans (R := Ω₀) (S := R₀) (A := G) inferInstance inferInstance)

end Stage.Geometry
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
