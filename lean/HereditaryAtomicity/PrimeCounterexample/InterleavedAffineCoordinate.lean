import HereditaryAtomicity.PrimeCounterexample.InterleavedSeedNormalization
import Mathlib.Algebra.Polynomial.Expand

/-! # A finite affine order over the moving root of its seed coordinate -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {k A K : Type*} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
    [Algebra k[X] A] [IsScalarTower k k[X] A]

/-- If the old seed is the Nth power of t, evaluating a polynomial at the
old seed amounts to first expanding all exponents by N and evaluating at t.
Consequently the order is finite over the polynomial action defined by t. -/
theorem finite_over_root_coordinate [Module.Finite k[X] A] (t : A) {N : ℕ}
    (ht : t^N = algebraMap k[X] A X) : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite := by
  apply RingHom.Finite.of_comp_finite (f := (expand k N).toRingHom)
  have eq : (aeval t).toRingHom.comp (expand k N).toRingHom = algebraMap k[X] A := by
    apply RingHom.ext
    intro f
    change aeval t (expand k N f) = algebraMap k[X] A f
    rw [expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X,ht,aeval_algebraMap_apply,aeval_X_left_apply]
  rw [eq]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- A transcendental root coordinate in a finite field stage belongs to
the normalization over the original seed. Its new polynomial action is
faithful as well as finite. -/
theorem normalization_root_coordinate [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Module.Finite k[X] (integralClosure k[X] K)] (t : K) (trans : Transcendental k t)
    {N : ℕ} (hN : 0<N) (pow : t^N=algebraMap k[X] K X) :
    ∃ z : integralClosure k[X] K, (z:K)=t ∧
      (aeval z : k[X] →ₐ[k] (integralClosure k[X] K)).toRingHom.Finite ∧
      Function.Injective (aeval z : k[X] →ₐ[k] (integralClosure k[X] K)) := by
  have ht : IsIntegral k[X] t := (pow ▸ isIntegral_algebraMap (R := k[X]) (A := K) (x := X)).of_pow hN
  let z : integralClosure k[X] K := ⟨t,ht⟩
  refine ⟨z,rfl,finite_over_root_coordinate z (N := N) (Subtype.ext pow),?_⟩
  exact transcendental_iff_injective.mp fun h => trans (h.algHom ((integralClosure k[X] K).val.restrictScalars k))

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
