import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.MixedDimension

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open IdealEndpointSeed MixedAdaptiveTower MixedRoundPreparation MixedGeometricSeed
open scoped IdealEndpointSeed MixedPrimeAlgebra Classical

variable (p d ℓ b : ℕ) [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)

/-- Every marked run over this seed has the prescribed diagonal dimension
and transcendence degree, including runs with interposed balanced jobs. -/
theorem dimensions [Algebra (ConstantClosure p) (U p d)] (V : IdealEndpointAdaptiveTower.Run p (retained p d ℓ b hl hb) hl) :
    ringKrullDim V.unionRing = (d+1 : ℕ) ∧ Algebra.trdeg (ZMod p) (FractionRing V.unionRing) = (d+1 : ℕ) := by
  let A := MvPolynomial (Option (Fin d)) (ZMod p)
  let B := Coordinates (Fin d) (ZMod p) ℓ b
  let e := (MvPolynomial.renameEquiv (ZMod p) (finSuccEquiv d)).toRingEquiv
  let E := equiv p d ℓ b hl hb
  let j := V.seedIntoUnion.comp (E.toRingHom.comp ((algebraMap A B).comp e.toRingHom))
  let : Module.Finite A B := (coordinate_finite_free (σ := Fin d) (k := ZMod p) (b := b) hl).1
  let : FaithfulSMul A B := coordinate_faithful (σ := Fin d) (k := ZMod p) (b := b) hl
  have hseed : Function.Injective V.seedIntoUnion :=
    fun _ _ hh => Subtype.ext (congrArg (fun x : V.unionRing => (x : U p d)) hh)
  apply dimensions_of_mvPolynomial_seed (p := p) (k := ZMod p) (d+1) j
    (hseed.comp (E.injective.comp ((FaithfulSMul.algebraMap_injective A B).comp e.injective)))
  apply RingHom.IsIntegral.trans _ _ _ V.seed_integral
  apply RingHom.IsIntegral.trans _ _ _ (RingHom.Finite.of_surjective _ E.surjective).to_isIntegral
  exact RingHom.IsIntegral.trans _ _ (RingHom.Finite.of_surjective _ e.surjective).to_isIntegral
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral A B))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
