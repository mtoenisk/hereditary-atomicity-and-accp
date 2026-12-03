import HereditaryAtomicity.PrimeCounterexample.TwoEndpointConcreteExample
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointCoordinateSeed

/-! # Two comaximal endpoint chains in every positive dimension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

open MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed MixedGeometricSeed Factorization
open scoped MixedPrimeAlgebra
attribute [local instance] ZMod.algebra

variable (p r : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin ((r-1)+1)) Ω
private local instance : Algebra Ω U := (constantsMap p (r-1)).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p

/-- The strongly atomic example has the two polynomial endpoints as generators
of strict chains in its arithmetic union. It is hereditarily atomic and
normal, and fails weak ACCP. -/
theorem exists_positive_dimension_two_endpoint_example (hr : 0 < r) :
    ∃ (D : Subring U) (z w : D), (z : U) = coordinate p (r-1) 0 ∧ w = z-1 ∧
      IsCoprime z w ∧ HasStrictPrincipalIdealChainAt z ∧ HasStrictPrincipalIdealChainAt w ∧
      ringKrullDim D = r ∧ Algebra.trdeg (ZMod p) (FractionRing D) = r ∧
      CharP D p ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
      (∀ E : Finset D, (∃ x ∈ E, x ≠ 0) → ∃ a : D, IsMaximalCommonDivisor E a) ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  obtain ⟨V,h₀,shift,coprime,left,right,⟨dim,trdeg⟩,hp,normal,hereditary,mcd,strong,weak⟩ :=
    PositiveDimension.exists_normal_strongly_atomic_not_weakACCP p (r-1)
  have eq : r-1+1 = r := by omega
  let D := @Subalgebra.toSubring ℤ U _ _ (Ring.toIntAlgebra _) V.run.domain
  refine ⟨D,V.run.ep 0 false,V.run.ep 0 true,
    (history_seed_coordinates p (r-1) V h₀).1,shift,coprime,left,right,?_,?_,hp,
    normal,hereditary,mcd,strong,weak⟩
  · exact dim.trans (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) eq)
  · exact trdeg.trans (congrArg (fun n : ℕ => (n : Cardinal)) eq)

/-- A selected arithmetic carrier for the positive-dimensional example. -/
def selectedTwoEndpointRing (hr : 0 < r) : Subring U :=
  (exists_positive_dimension_two_endpoint_example p r hr).choose

theorem selectedTwoEndpointRing_properties (hr : 0 < r) :
    let D := selectedTwoEndpointRing p r hr
    ringKrullDim D = r ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  obtain ⟨z,w,_,_,_,_,_,dim,_,_,normal,hereditary,_,strong,weak⟩ :=
    (exists_positive_dimension_two_endpoint_example p r hr).choose_spec
  exact ⟨dim,normal,hereditary,strong,weak⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
