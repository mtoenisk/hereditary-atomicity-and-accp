import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChartBase
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceBaseEtale
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChartField
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChartQuotient
import HereditaryAtomicity.PrimeCounterexample.MixedFamilyDefect
import HereditaryAtomicity.PrimeCounterexample.MixedSlicePointBound

/-! # Uniform point counts on the integral slope fibres of a finite étale chart

The constant is chosen from the fixed family before the finite field or the
slope specialization. An integral fibre supplies the normal curve and a
surjective map onto its fraction field from the specialized generic algebra.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart

open Polynomial
open scoped Polynomial RatFunc TensorProduct

/-- One constant bounds rational points in all integral specializations of a
fixed finite étale algebra over a principal open of the parameter line. -/
theorem exists_uniform_good_slice_bound (U T B : Type*) [CommRing U] [CommRing T] [CommRing B]
    [Algebra U T] [Algebra U B] [Algebra U[X] T] [IsScalarTower U U[X] T]
    [Algebra U[X] B] [Algebra T B] [IsScalarTower U T B] [IsScalarTower U[X] T B]
    (h : U[X]) [IsLocalization.Away h T] [Module.Finite T B] [Algebra.Etale T B]
    (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, ∀ (k : Type*) [Field k] [Fintype k] [CharP k p] [Algebra U k]
      [IsDomain (k ⊗[U] B)], ∀ e s : ℕ, Fintype.card k = p^e*s → p^e ≤ s →
      g^2 + 3*g + 1 < p^e → Nat.card ((k ⊗[U] B) →ₐ[k] k) ≤ Fintype.card k + 2*g*s + p^e := by
  classical
  obtain ⟨g, hdefect⟩ := MixedFamilyDefect.exists_uniform_defect U T B h
  refine ⟨g, ?_⟩
  intro k _ _ _ _ _ e s hc hs hg
  let S := k ⊗[U] T
  let A := k ⊗[U] B
  suffices bound : ∀ (K : Type _) [Field K] [Algebra A K] [IsFractionRing A K],
      Nat.card (A →ₐ[k] k) ≤ Fintype.card k + 2*g*s + p^e by
    exact bound (FractionRing A)
  intro K _ _ _
  let f := h.map (algebraMap U k)
  let _ := polynomialAlgebra U k T
  let _ := baseAlgebra U k T B
  have := polynomialAlgebra_tower U k T
  have := baseAlgebra_tower U k T B
  have : IsLocalization.Away f S := baseLocalization U k T h
  have : Nontrivial S := (algebraMap S A).domain_nontrivial
  have hf : f ≠ 0 := specialized_polynomial_ne_zero U k T h
  obtain ⟨hfin,het⟩ := finite_etale U k T B
  have : Module.Finite S A := hfin
  have : Algebra.Etale S A := het
  let _ := MixedFiniteSliceChartField.polynomialAlgebra k S A
  let _ := MixedFiniteSliceChartField.fractionAlgebra k[X] A K
  let _ := MixedFiniteSliceChartField.fractionAlgebra k A K
  let _ := MixedFiniteSliceChartField.rationalAlgebra k S A K f hf
  have := MixedFiniteSliceChartField.constants_tower k S A
  have : IsScalarTower k[X] S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k[X] A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := MixedFiniteSliceChartField.fraction_constants_tower k S A K
  have := MixedFiniteSliceChartField.polynomial_rational_tower k S A K f hf
  have := MixedFiniteSliceChartField.chart_dedekind k S A f hf
  obtain ⟨hff, hsep⟩ := MixedFiniteSliceChartField.functionField_separable k S A K f hf
  have : FunctionField k K := hff
  have : Algebra.IsSeparable k⟮X⟯ K := hsep
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let _ := (parameterMap T h hf).toAlgebra
  obtain ⟨π,hπ⟩ := exists_slice_quotient (T := T) (B := B) h hf K (by
    intro a
    change algebraMap A K (algebraMap S A ((1 : k) ⊗ₜ[U] algebraMap U[X] T a)) =
      algebraMap A K (algebraMap S A (algebraMap k[X] S (a.map (algebraMap U k))))
    rw [specialization_compat U k T])
  have hD := hdefect k (algebraMap U k) (parameterMap_polynomial h hf) K π hπ
  rw [hc]
  exact MixedSlicePointBound.punctured_point_bound k K p e s g hD hc hs hg A S f

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart
