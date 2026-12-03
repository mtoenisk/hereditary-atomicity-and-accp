import HereditaryAtomicity.PrimeCounterexample.MixedVerticalMonodromy
import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedVerticalCompositumField

/-! # The actual vertical family over the compositum with algebraic constants -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

open Polynomial MixedCommonLineCritical MixedCommonLineBaseChange
open scoped Polynomial

attribute [local instance] Polynomial.algebra geometricAlgebra

variable (k : Type*) [Field k]

/-- The original four coordinate homomorphisms agree in the actual compositum with
the coefficient homomorphism defining the ramified common vertical line. -/
theorem geometric_coordinate_map :
    (algebraMap (LineField k) (GeometricField k)).comp
      ((fieldEquiv k).toRingHom.comp (algebraMap (MvPolynomial (Fin 4) k) (UniversalField k))) =
      (algebraMap (ClosedConstants k)[X] (GeometricField k)).comp
        (verticalMap (k := k) (slopes (L := ClosedConstants k) k)) :=
  verticalMap_eq k _ (geometric_X k) (geometric_C k)

/-- Changing constants on each literal arithmetic section gives the identical polynomial
in the common-pencil inertia construction. -/
theorem verticalTagged_geometric {J : Type*} [Fintype J] (e w : k) (h : J → k) (slot : J → ℕ)
    (m n : ℕ) :
    (verticalTagged e w h slot m n).map (algebraMap (LineField k) (GeometricField k)) =
      (MixedTangentLineMap.universalTagged e w h slot m n).map
        ((algebraMap (ClosedConstants k)[X] (GeometricField k)).comp
          (verticalMap (k := k) (slopes (L := ClosedConstants k) k))) := by
  rw [← geometric_coordinate_map]
  unfold verticalTagged
  rw [← MixedVerticalParameters.universalTagged_map]
  simp only [Polynomial.map_map]

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
