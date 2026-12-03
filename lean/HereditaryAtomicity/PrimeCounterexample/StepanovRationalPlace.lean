import HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
import HereditaryAtomicity.PrimeCounterexample.StepanovPuncturedChart

/-! # A rational point on a normal affine chart gives a degree-one place -/

namespace HereditaryAtomicity.PrimeCounterexample.StepanovPlaces

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc

noncomputable section

variable (k K : Type*) [Field k] [Field K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance pointChartRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

omit [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
/-- Evaluation on the finite coordinate normalization has a maximal nonzero
kernel and its place has residue degree one over the constants. -/
theorem exists_degree_one_place_of_eval (φ : ringOfIntegers k K →ₐ[k] k) :
    ∃ P : HeightOneSpectrum (ringOfIntegers k K),
      P.asIdeal = RingHom.ker φ.toRingHom ∧ placeDegree k K (.inl P) = 1 := by
  have hs : Function.Surjective φ := fun c => ⟨algebraMap k _ c, by simp⟩
  have hm := RingHom.ker_isMaximal_of_surjective φ.toRingHom hs
  let P : HeightOneSpectrum (ringOfIntegers k K) :=
    ⟨RingHom.ker φ.toRingHom, hm.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hm (ringOfIntegers.not_isField k K)⟩
  refine ⟨P, rfl, ?_⟩
  change Module.finrank k (ringOfIntegers k K ⧸ RingHom.ker φ.toRingHom) = 1
  exact (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self k)

variable (A : Type*) [CommRing A] [IsIntegrallyClosed A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Algebra A K] [IsFractionRing A K] [IsScalarTower k[X] A K]

/-- Restrict the punctured-chart inclusion to the polynomial constants. -/
abbrev finiteChartMap : ringOfIntegers k K →ₐ[k] A :=
  (show ringOfIntegers k K →ₐ[k[X]] A from
    StepanovPuncturedChart.normalizationMap k[X] A K).restrictScalars k

omit [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
/-- A rational point of any normal affine model over the coordinate line
therefore gives a degree-one place counted by the valuation upper bound. -/
theorem exists_degree_one_place_of_normal_chart (φ : A →ₐ[k] k) :
    ∃ P : HeightOneSpectrum (ringOfIntegers k K),
      P.asIdeal = RingHom.ker (φ.comp (finiteChartMap k K A)).toRingHom ∧
        placeDegree k K (.inl P) = 1 :=
  exists_degree_one_place_of_eval k K (φ.comp (finiteChartMap k K A))

end
end HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
