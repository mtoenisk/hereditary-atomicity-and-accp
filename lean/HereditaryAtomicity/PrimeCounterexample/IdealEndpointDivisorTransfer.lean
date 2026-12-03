import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorProbes

/-! # Testing an entire scalar-extended component on a normal affine model

Every coordinate of the target affine ring embeds into the image of the
model in the divisor residue field. Lifting all coordinates at once gives
the actual specialization for arbitrary transverse and polynomial coefficients.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

open Polynomial IdealEndpointFibreDegrees

variable {A M E : Type*} [CommRing A] [CommRing M] [Field E]
variable (Q : Ideal A) [Q.IsPrime] (φ : M →+* Q.ResidueField)
    (hφ : Function.Injective φ) (hA : ∀ a : A, algebraMap A Q.ResidueField a ∈ φ.range)

private def rangeEquiv {Y : Type*} [Field Y] (g : M →+* Y) (hg : Function.Injective g) :
    M ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
      ⟨fun _ _ he => hg (congrArg Subtype.val he),g.rangeRestrict_surjective⟩

/-- The canonical lifts of the coordinates to the chosen normal model. -/
def coordinateMap : A →+* M :=
  (rangeEquiv φ hφ).symm.toRingHom.comp
    ((algebraMap A Q.ResidueField).codRestrict φ.range hA)

@[simp] theorem realization_coordinateMap (a : A) :
    φ (coordinateMap Q φ hφ hA a) = algebraMap A Q.ResidueField a := by
  change ((rangeEquiv φ hφ) ((rangeEquiv φ hφ).symm
    ⟨algebraMap A Q.ResidueField a,hA a⟩) : Q.ResidueField) = _
  rw [RingEquiv.apply_symm_apply]

theorem residueTests_of_image [IsDomain M] [IsIntegrallyClosed M] [PerfectField E]
    (s : M →+* E) (H W : A) (F : A[X]) {m n q : ℕ} (hn : 1 < n) (hF : F.natDegree < n)
    (hm : (m : E) ≠ 0) (hz : s (coordinateMap Q φ hφ hA H) = 0 → H ∈ Q)
    (hi : let v := s.comp (coordinateMap Q φ hφ hA)
      Irreducible (protectedPolynomial (v H) (v H) (v W) (F.map v) m n q)) :
    ResidueTests (algebraMap A Q.ResidueField) H W F m n q := by
  let j := coordinateMap Q φ hφ hA
  let := φ.toAlgebra
  have : IsFractionRing M Q.ResidueField := isFractionRing_of_image Q φ hφ hA
  have he : φ.comp j = algebraMap A Q.ResidueField := RingHom.ext (realization_coordinateMap Q φ hφ hA)
  have hbranch : s (j H) = 0 → j H = 0 := fun h => hφ (by
    rw [map_zero,realization_coordinateMap,Ideal.algebraMap_residueField_eq_zero]
    exact hz h)
  change Irreducible (protectedPolynomial (s (j H)) (s (j H)) (s (j W)) (F.map (s.comp j)) m n q) at hi
  have hp := protected_tests_of_finite_point (L := Q.ResidueField) s (j H) (j W) (F.map j)
    hn (natDegree_map_le.trans_lt hF) hm hbranch (by simpa only [Polynomial.map_map] using hi)
  change ResidueTests φ (j H) (j W) (F.map j) m n q at hp
  rw [← he]
  simpa only [ResidueTests,RingHom.comp_apply,Polynomial.map_map] using hp

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction
