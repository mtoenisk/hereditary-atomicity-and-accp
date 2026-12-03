import HereditaryAtomicity.PrimeCounterexample.InterleavedRootInfinity
import HereditaryAtomicity.PrimeCounterexample.InterleavedSeparableInfinity

/-! # Propagating the moving separating coordinate along the physical tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial FunctionField CharTwoCounterexample
open scoped Polynomial RatFunc WithZero

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- The boundary belongs to the chart with this stage's separating coordinate. -/
def MovingPoleChart.valuation (C : MovingPoleChart (k := k) K) : Valuation K ℤᵐ⁰ := by
  letI := (aeval C.coordinate : k[X] →ₐ[k] K).toRingHom.toAlgebra
  letI := (rationalParameter C.coordinate C.transcendental).toRingHom.toAlgebra
  letI : IsScalarTower k[X] k⟮X⟯ K := IsScalarTower.of_algebraMap_eq
    (fun f => (rationalParameter_polynomial C.coordinate C.transcendental f).symm)
  letI := C.finite
  letI := C.separable
  exact C.infinity.point.valuation K

variable [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
private theorem rationalParameter_map (z : K) (hz : Transcendental k z)
    (hz' : Transcendental k (algebraMap K L z)) :
    (algebraMap K L).comp (rationalParameter z hz).toRingHom =
      (rationalParameter (algebraMap K L z) hz').toRingHom := by
  apply IsFractionRing.ringHom_ext (A := k[X])
  intro f
  change algebraMap K L (rationalParameter z hz (algebraMap k[X] k⟮X⟯ f))=_
  rw [rationalParameter_polynomial]
  change algebraMap K L (aeval z f)=rationalParameter (algebraMap K L z) hz' (algebraMap k[X] k⟮X⟯ f)
  rw [rationalParameter_polynomial,aeval_algebraMap_apply]

/-- After a separable step the same coordinate gives the new chart,
and the valuation read from its unique rational infinity agrees on every
element with the boundary selected in the physical construction. -/
theorem MovingPoleChart.separable_extension (C : MovingPoleChart (k := k) K)
    (w : Valuation L ℤᵐ⁰) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(C.valuation a)^Module.finrank K L) :
    ∃ T : MovingPoleChart (k := k) L, T.coordinate=algebraMap K L C.coordinate ∧ T.valuation=w := by
  let z := algebraMap K L C.coordinate
  have hz : Transcendental k z := (transcendental_algebraMap_iff (algebraMap K L).injective).mpr C.transcendental
  let := (aeval C.coordinate : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let := (aeval z : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let := (rationalParameter C.coordinate C.transcendental).toRingHom.toAlgebra
  let := (rationalParameter z hz).toRingHom.toAlgebra
  let : IsScalarTower k⟮X⟯ K L := IsScalarTower.of_algebraMap_eq'
    (rationalParameter_map C.coordinate C.transcendental hz).symm
  let : IsScalarTower k[X] k⟮X⟯ K := IsScalarTower.of_algebraMap_eq
    (fun f => (rationalParameter_polynomial C.coordinate C.transcendental f).symm)
  let : IsScalarTower k[X] k⟮X⟯ L := IsScalarTower.of_algebraMap_eq
    (fun f => (rationalParameter_polynomial z hz f).symm)
  let : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq (fun c => (aeval_C ..).symm)
  let : IsScalarTower k k[X] L := IsScalarTower.of_algebraMap_eq (fun c => (aeval_C ..).symm)
  let := C.finite
  let := C.separable
  let : _root_.FunctionField k L := Module.Finite.trans K L
  let : Algebra.IsSeparable k⟮X⟯ L := Algebra.IsSeparable.trans k⟮X⟯ K L
  obtain ⟨P,hP⟩ := rationalInfinity_of_scaled_boundary C.infinity w hw scale
  exact ⟨⟨z,hz,inferInstance,inferInstance,P⟩,rfl,hP⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
