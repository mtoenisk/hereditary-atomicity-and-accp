import HereditaryAtomicity.PrimeCounterexample.MixedFairCounterexample
import HereditaryAtomicity.PrimeCounterexample.MixedCurveClassification

/-! # The mixed construction in every positive finite dimension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

open MixedGeometricSeed MixedEndpoints MixedPoints Factorization
open scoped MixedPrimeAlgebra TensorProduct

section Dimension
variable (p r : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin ((r-1)+1)) Ω
private local instance : Algebra Ω U := (constantsMap p (r-1)).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
local notation "V" => PositiveDimension.selectedFairTower p (r-1)

/-- For every prime and positive finite dimension, the selected mixed
domain and its explicit birational subring have their respective
factorization properties on the same chain. -/
theorem positive_dimension_example (hr : 0 < r) :
    let K := FinalConstants p (V).C
    CharP (V).unionRing p ∧ Conclusion p r (V).unionRing (V).e ∧
      IsIntegrallyClosed (V).unionRing ∧ FunctionField.IsFullConstantField K (FractionRing (V).unionRing) ∧
      BirationalWitness.MixedProperties p r (V).e ∧
      ∀ (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        IsDomain (L ⊗[K] (V).unionRing) ∧ IsIntegrallyClosed (L ⊗[K] (V).unionRing) := by
  obtain ⟨hp,main,normal,constants,subring,extensions⟩ := PositiveDimension.selected_example_with_subring p (r-1)
  have dim : r-1+1 = r := by omega
  exact ⟨hp,(congrArg (fun d => Conclusion p d (V).unionRing (V).e) dim).mp main,
    normal,constants,(congrArg (fun d => BirationalWitness.MixedProperties p d (V).e) dim).mp subring,extensions⟩

/-- For every positive dimension there exists a mixed domain with a full
constant field, geometric normality, and the explicit birational witness. -/
theorem exists_positive_dimension_example (hr : 0 < r) :
    ∃ (D : Subring U) (e : ℕ → D) (K : IntermediateField (ZMod p) Ω) (coeff : Algebra K D),
      letI := coeff
      CharP D p ∧ Conclusion p r D e ∧ IsIntegrallyClosed D ∧
        FunctionField.IsFullConstantField K (FractionRing D) ∧
        BirationalWitness.MixedProperties p r e ∧
        ∀ (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
          IsDomain (L ⊗[K] D) ∧ IsIntegrallyClosed (L ⊗[K] D) := by
  refine ⟨(V).unionRing,(V).e,FinalConstants p (V).C,(V).toRun.unionAlgebra,?_⟩
  exact positive_dimension_example p r hr

end Dimension

section Curve
variable (p : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (0+1)) Ω
private local instance : Algebra Ω U := (constantsMap p 0).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
local notation "D" => PositiveDimension.selectedFairRing p 0

/-- On the mixed curve every normal subring is weak-ACCP. Frobenius
images are precisely the normal subrings that fail ACCP. -/
theorem selected_mixed_curve_normal_subrings (S : Subring D) [IsIntegrallyClosed S] :
    IsWeakACCP S ∧ (¬ WfDvdMonoid S ↔ ∃! b : ℕ, S = (iterateFrobenius D p b).range) := by
  let : IsIntegrallyClosed D := PositiveDimension.selected_fair_normal p 0
  exact (PositiveDimension.selected_fair_conclusion p 0).normal_curve_subrings S

end Curve
end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
