import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeneric
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # Generic rank of the global ideal-endpoint algebra

The independent ratio powers give the lower bound. The global
coefficient equivalence embeds the ordinary algebra into an old free
module of the same rank, even when the coefficient ideals are nonprincipal.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped Polynomial nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {A E : Type*} [CommRing A] [IsDomain A] [Field E] [Algebra A E]

/-- The rank over the old ring is exactly the degree of the eliminant. -/
theorem extension_finrank (J : Ideal A) {y : E} [Module.Finite A (extension J y)]
    {H W : A} {Q : A[X]} {m n q ℓ : ℕ} (hm : 0 < m) (hmeq : m = ℓ*q)
    (hQ : Q.natDegree < n) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : aeval y (eliminant H W Q m n q) = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Module.finrank A (extension J y) = m+n := by
  let e := coefficientEquiv J hm hmeq hQ hy hp hgen hli
  let f : Coefficients J m n →ₗ[A] (Fin (m+n) → A) := LinearMap.pi fun i =>
    (J^(m-1-i.val)).subtype.comp (LinearMap.proj i)
  have hf : Function.Injective f := fun x x' h => funext fun i => Subtype.ext (congrFun h i)
  apply le_antisymm
  · simpa using ((f.comp e.symm.toLinearMap).finrank_le_finrank_of_injective
      (hf.comp e.symm.injective))
  · have h : LinearIndependent A (fun i : Fin (m+n) => (ratio J y)^i.val) :=
      LinearIndependent.of_comp (extension J y).val.toLinearMap hli
    simpa using h.fintype_card_le_finrank

/-- The ranks in the affine weighted norm computation are the same ranks. -/
theorem extension_fraction_finrank (J : Ideal A) {y : E} [Module.Finite A (extension J y)]
    [FaithfulSMul A (extension J y)]
    {H W : A} {Q : A[X]} {m n q ℓ : ℕ} (hm : 0 < m) (hmeq : m = ℓ*q)
    (hQ : Q.natDegree < n) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : aeval y (eliminant H W Q m n q) = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Module.finrank (FractionRing A) (FractionRing (extension J y)) = m+n := by
  rw [IsFractionRing.finrank_eq A (FractionRing A) (extension J y) (FractionRing (extension J y))]
  exact extension_finrank J hm hmeq hQ hy hp hgen hli

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
