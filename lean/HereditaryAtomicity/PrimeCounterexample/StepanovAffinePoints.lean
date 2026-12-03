import HereditaryAtomicity.PrimeCounterexample.StepanovBasic
import HereditaryAtomicity.ThirdParty.RiemannRoch.FunctionField.Divisor
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Counting affine geometric points by their kernels

The residue degree bounds the number of distinct evaluations with a fixed
kernel. Consequently this bound also applies to an arbitrary finite set of
points satisfying a prescribed Frobenius relation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc Classical

variable {k A Ω : Type*} [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω]

/-- A point of an affine domain of positive transcendence degree over an
algebraic extension of the constants has nonzero prime kernel. -/
def pointPrime [Algebra.IsAlgebraic k Ω] (hA : ∃ x : A, Transcendental k x)
    (f : A →ₐ[k] Ω) : HeightOneSpectrum A where
  asIdeal := RingHom.ker f.toRingHom
  isPrime := RingHom.ker_isPrime f.toRingHom
  ne_bot := by
    intro h
    obtain ⟨a, ha⟩ := hA
    exact ha ((isAlgebraic_algHom_iff f ((RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr h)).mp
      (Algebra.IsAlgebraic.isAlgebraic (R := k) (f a)))

/-- Counting a finite family of evaluations uses only the residue degrees of
its actual distinct kernels. The target field may be infinite. -/
theorem card_le_sum_degree [Algebra.IsAlgebraic k Ω] (hA : ∃ x : A, Transcendental k x)
    (T : Finset (A →ₐ[k] Ω))
    (hfin : ∀ f ∈ T, Module.Finite k (A ⧸ RingHom.ker f.toRingHom)) :
    T.card ≤ ∑ P ∈ T.image (pointPrime hA), Module.finrank k (A ⧸ P.asIdeal) := by
  classical
  rw [Finset.card_eq_sum_card_image (pointPrime hA) T]
  apply Finset.sum_le_sum
  intro P hP
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hP
  let I := RingHom.ker g.toRingHom
  let : Module.Finite k (A ⧸ I) := hfin _ hg
  let s := T.filter fun f => pointPrime hA f = pointPrime hA g
  let lift (f : s) : (A ⧸ I) →ₐ[k] Ω :=
    Ideal.Quotient.liftₐ I f.1 (by
      intro a ha
      have hi := congrArg HeightOneSpectrum.asIdeal (Finset.mem_filter.mp f.property).2
      change a ∈ (pointPrime hA f.val).asIdeal
      rw [hi]
      exact ha)
  have hinj : Function.Injective lift := by
    intro f g h
    apply Subtype.ext
    exact AlgHom.ext fun x => DFunLike.congr_fun h (Ideal.Quotient.mk I x)
  exact (show s.card ≤ Nat.card ((A ⧸ I) →ₐ[k] Ω) by
    simpa using Nat.card_le_card_of_injective lift hinj).trans (card_algHom_le_finrank k _ Ω)

variable (k K : Type*) [Field k] [Field K] [Algebra k⟮X⟯ K] [Algebra k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance stepanovAffinePointsRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The normalized finite chart contains the transcendental coordinate. -/
theorem ringOfIntegers_transcendental : ∃ x : ringOfIntegers k K, Transcendental k x := by
  refine ⟨algebraMap k[X] (ringOfIntegers k K) Polynomial.X, ?_⟩
  apply (transcendental_algebraMap_iff ?_).mpr (Polynomial.transcendental_X k)
  exact FaithfulSMul.algebraMap_injective k[X] _

variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

/-- The kernel of a geometric point as a finite place of the function field. -/
def finitePlace (f : ringOfIntegers k K →ₐ[k] Ω) : PlaceA k K :=
  Sum.inl (pointPrime (ringOfIntegers_transcendental k K) f)

/-- The affine point count is bounded by the sum of the degrees of its places. -/
theorem affine_card_le_places (T : Finset (ringOfIntegers k K →ₐ[k] Ω)) :
    T.card ≤ ∑ P ∈ T.image (finitePlace k K), placeDegree k K P := by
  let prime := pointPrime (Ω := Ω) (ringOfIntegers_transcendental k K)
  let ι : HeightOneSpectrum (ringOfIntegers k K) ↪ PlaceA k K := ⟨Sum.inl, Sum.inl_injective⟩
  have heq : T.image (finitePlace k K) = (T.image prime).map ι := by
    simp only [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [heq, Finset.sum_map]
  apply card_le_sum_degree
  intro f _
  change Module.Finite k (ringOfIntegers k K ⧸ (prime f).asIdeal)
  infer_instance

end HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints
