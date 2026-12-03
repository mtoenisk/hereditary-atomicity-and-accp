import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGenericRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedChart
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Dimensions of the geometric fibres of the marked chart

The global signed coefficient expansion gives the generic rank. Finite
flatness propagates it to every field-valued point, including the points
where the images of the old marked generators are zero.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct nonZeroDivisors

variable {A E : Type*} [CommRing A] [IsDomain A] [Field E] [Algebra A E]

/-- At any field-valued point of a domain the dimension of a finite flat
module after base change equals its generic rank. -/
theorem finrank_field_fibre_of_flat (k M : Type*) [Field k] [Algebra A k] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Flat A M] :
    Module.finrank k (k ⊗[A] M) = Module.finrank A M := by
  let p : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let P := p.comap (algebraMap A k)
  calc
    Module.finrank k (k ⊗[A] M) = Module.rankAtStalk (k ⊗[A] M) p := by simp
    _ = Module.rankAtStalk M P := Module.rankAtStalk_baseChange p
    _ = Module.finrank A M := (P.asIdeal.finrank_fiber_eq_rankAtStalk (M := M)).symm.trans
      (P.asIdeal.finrank_fiber_eq_finrank (M := M))

theorem extension_fibre_finrank (k : Type*) [Field k] [Algebra A k] (J : Ideal A) {y : E}
    [Module.Finite A (extension J y)] [Module.Flat A (extension J y)]
    {H W : A} {Q : A[X]} {m n q ℓ : ℕ} (hm : 0 < m) (hmeq : m = ℓ*q)
    (hQ : Q.natDegree < n) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : aeval y (eliminant H W Q m n q) = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Module.finrank k (k ⊗[A] extension J y) = m+n :=
  (finrank_field_fibre_of_flat k (extension J y)).trans
    (extension_finrank J hm hmeq hQ hy hp hgen hli)

/-- The rank of the actual chart after specialization. Its nonzero principal
power and the independent generic powers ensure finite projectivity. -/
theorem chart_fibre_finrank {B : Type*} [CommRing B] [Algebra A B] [Algebra B E]
    [IsScalarTower A B E] (k : Type*) [Field k] [Algebra B k] [Algebra A k]
    [IsScalarTower A B k] (M : Submonoid A) [IsLocalization M B] (J : Ideal A) {y : E}
    {H W : A} {Q : A[X]} {m n q ℓ : ℕ} (hm : 0 < m) (hmeq : m = ℓ*q)
    (hQ : Q.natDegree < n) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0)
    (hgen : aeval y (eliminant H W Q m n q) = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Module.finrank k (k ⊗[B] Chart B J y) = m+n := by
  have hl : ℓ ≠ 0 := fun h => hm.ne' (by simp [hmeq, h])
  have hI : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hl hH hp
  let := finite_extension J y (J.fg_of_isUnit (IsFractionRing.injective A _) hI) H W Q
    hm hmeq hQ hy hp hgen
  let := projective_extension J hI hm hmeq hQ hy hp hgen hli
  rw [(chartFibreEquiv (B := B) k M J y).toLinearEquiv.finrank_eq]
  exact extension_fibre_finrank k J hm hmeq hQ hy hp hgen hli

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
