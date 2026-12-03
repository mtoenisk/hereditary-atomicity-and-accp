import HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection
import HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants

/-! # Positive pole of a moving projection coordinate on the unique boundary

The fixed polynomial seed and the finite moving projection have the same
dimension. Their dimensions force the distinguished moving coordinate to be
transcendental. On a normal affine stage with one boundary, it therefore
has a strictly positive normalized pole.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm
attribute [local instance] FractionRing.liftAlgebra

theorem transcendental_of_moving_projection {k U : Type*} [Field k] [Field U] [Algebra k U]
    {d : ℕ} (G : Subalgebra k U) (fixed : MvPolynomial (Fin (d+1)) k →ₐ[k] G)
    (hf : Function.Injective fixed) (e : G) (u : Fin d → G)
    (fin : Module.Finite (Algebra.adjoin k (insert e (Set.range u))) G) : Transcendental k e := by
  have hi := (MvPolynomial.algebraicIndependent_X (Fin (d+1)) k).map' hf
  have hd : ((d+1 : ℕ) : Cardinal) ≤ Algebra.trdeg k G := by simpa using hi.lift_cardinalMk_le_trdeg
  have ht := MixedProjection.block_transcendenceBasis_of_finite G (Fin.cons e u)
    (by rw [Fin.range_cons]; exact fin) hd
  exact ht.1.transcendental 0

/-- Both colours can be reoriented from their finite projections; no separate
pole-propagation premise is needed for the old retained endpoint. -/
theorem positive_size_of_transcendental {k : Type*} [Field k] {d : ℕ}
    (G : Type*) [CommRing G] [IsDomain G] [IsIntegrallyClosed G] [Algebra (Seed (Fin (d+1)) k) G]
    [Module.Finite (Seed (Fin (d+1)) k) G] [FaithfulSMul (Seed (Fin (d+1)) k) G]
    [Algebra k G] [IsScalarTower k (Seed (Fin (d+1)) k) G]
    [Algebra.IsSeparable (FractionRing (Seed (Fin (d+1)) k)) (FractionRing G)]
    (Q : BoundaryFibre (ι := Fin (d+1)) (k := k) G) (hq : ∀ q, q=Q)
    (e : G) (ht : Transcendental k e) :
    0 < size (ι := Fin (d+1)) (k := k) G e := by
  have he : e ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  apply lt_of_le_of_ne ((length (ι := Fin (d+1)) (k := k) G).nonneg e he)
  exact fun h => ht (MixedSizeConstants.isAlgebraic_of_size_zero G Q hq e he h.symm)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
