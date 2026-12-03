import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFinalGeometry
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPolynomialObstruction
import HereditaryAtomicity.PrimeCounterexample.MixedScheduledSelection

/-! # Two comaximal strict chains in every positive characteristic and every positive dimension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

open MixedAdaptiveTower MixedAdaptiveTower.PolynomialSeed MixedGeometricSeed Factorization
open scoped MixedPrimeAlgebra
attribute [local instance] ZMod.algebra

variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (s+1)) Ω
private local instance : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p

/-- One history produces the normal domain, the two comaximal seeds, and
strict principal chains starting at each of them. Its ordinary choices use
the simultaneous finite-field estimate for their own prepared labels. -/
theorem exists_normal_strongly_atomic_not_weakACCP :
    ∃ V : History (retained p s) (geometricEligible (MixedAdaptiveTower.PolynomialSeed.PositiveDimension.geometrySeed p s) (retained p s)),
      V.stage 0 = initialState p s ∧
      let D := V.run.domain
      let z := V.run.ep 0 false
      let w := V.run.ep 0 true
      w = z-1 ∧ IsCoprime z w ∧ HasStrictPrincipalIdealChainAt z ∧ HasStrictPrincipalIdealChainAt w ∧
      (ringKrullDim D = (s+1 : ℕ) ∧ Algebra.trdeg (ZMod p) (FractionRing D) = (s+1 : ℕ)) ∧
      CharP D p ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
      (∀ E : Finset D, (∃ x ∈ E, x ≠ 0) → ∃ d : D, IsMaximalCommonDivisor E d) ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  obtain ⟨V,h₀,result⟩ := exists_normal_strongly_atomic_not_weakACCP_of_count p s
    (fun _ _ _ B _ _ => B.uniformEntin)
  obtain ⟨shift,coprime,left,right,_⟩ := endpoint_obstruction p s V h₀
  obtain ⟨dim,normal,hereditary,mcd,strong,weak⟩ := result
  refine ⟨V,h₀,shift,coprime,left,right,dim,unionCharP V,normal,hereditary,?_,strong,weak⟩
  classical
  rintro E ⟨x,hx,hx0⟩
  let A := E.filter (· ≠ 0)
  obtain ⟨d,hd,hm⟩ := mcd A ⟨x,Finset.mem_filter.mpr ⟨hx,hx0⟩⟩
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨d,?_,fun c hc => hm c (fun y hy => hc y (Finset.mem_filter.mp hy).1)⟩
  intro y hy
  by_cases h : y = 0
  · simpa only [h] using dvd_zero d
  · exact hd y (Finset.mem_filter.mpr ⟨hy,h⟩)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

/- Preserve the original dimension-s+2 interface. -/
abbrev exists_normal_strongly_atomic_not_weakACCP (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.exists_normal_strongly_atomic_not_weakACCP p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed
