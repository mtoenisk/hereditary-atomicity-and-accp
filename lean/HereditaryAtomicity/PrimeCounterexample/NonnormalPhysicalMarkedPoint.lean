import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalJetTransfer

/-! # A point on the marked fibre of the actual arithmetic normalization -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

theorem exists_marked_point {k K : Type*} [Field k] [Field K] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] :
    ∃ β : integralClosure k[X] K →ₐ[k] AlgebraicClosure k, β (algebraMap k[X] _ X)=0 := by
  let A := integralClosure k[X] K
  let : Module.Finite k[X] A := AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc k) p
    (AffinePerfection.finite_over_frobenius_range k k[X] p)
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X])
    (inferInstance : Algebra.FiniteType k[X] A)
  let : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective ..).mpr fun x y h => by
    apply (IsFractionRing.injective k[X] (RatFunc k))
    apply (algebraMap (RatFunc k) K).injective
    rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K,← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K]
    exact congrArg Subtype.val h
  exact exists_geometric_point_at_seed

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
