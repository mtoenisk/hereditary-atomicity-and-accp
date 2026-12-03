import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChartBaseChange
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantDescent

/-! # Realizing the ordinary chart after extending its field of constants

The pushout identifying the old geometric stage, followed by the ordinary
chart comparison, identifies the tensor of the arithmetic successor with
the realized geometric successor. This identification carries the actual
arithmetic ideal and ratio coordinates.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct Polynomial

variable {k Ω A G E L : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [IsDomain A] [CommRing G] [IsDomain G] [Field E] [Field L]
    [Algebra k A] [Algebra k G] [Algebra Ω G] [Algebra A G]
    [IsScalarTower k A G] [IsScalarTower k Ω G] [Algebra.IsPushout k Ω A G]
    [Algebra A E] [Algebra G L] [Algebra A L] [IsScalarTower A G L]
    (g : E →ₐ[A] L) (J : Ideal A) {y : E}
    [Algebra k (extension J y)] [IsScalarTower k A (extension J y)]
    [Algebra Ω (extension (J.map (algebraMap A G)) (g y))]
    [IsScalarTower Ω G (extension (J.map (algebraMap A G)) (g y))]
    {H W : A} {F : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hi : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hi' : LinearIndependent G (fun i : Fin (m+n) => (g y)^i.val))

omit [IsDomain A] [IsDomain G] in
/-- The primitive Newton degree over geometric coefficients already gives
the same independent powers over every embedded arithmetic coefficient ring. -/
theorem independent_powers_of_geometric [FaithfulSMul A G] {M : ℕ}
    (h : LinearIndependent G (fun i : Fin M => (g y)^i.val)) :
    LinearIndependent A (fun i : Fin M => y^i.val) := by
  apply LinearIndependent.of_comp g.toLinearMap
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, map_pow] using h.restrict_scalars' A

omit [IsDomain A] [IsDomain G] in
/-- Change of ordinary coefficients commutes with an arbitrary old base ring. -/
theorem extensionCoeffMap_comp_ground {R : Type*} [CommRing R] [Algebra R A] :
    (extensionCoeffMap (S := G) g J y).comp
      ((algebraMap A (extension J y)).comp (algebraMap R A)) =
        (algebraMap G (extension (J.map (algebraMap A G)) (g y))).comp
          ((algebraMap A G).comp (algebraMap R A)) := by
  ext1 x
  apply Subtype.ext
  exact (extensionCoeffMap_apply g J y _).trans
    ((g.commutes (algebraMap R A x)).trans (IsScalarTower.algebraMap_apply A G L _))

include k Ω hm heq hy hp hH hF he hi hi'

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient-base realization is the geometric tensor of the selected
arithmetic chart, with the same ratio and divided generators. -/
def geometricChartEquiv :
    Ω ⊗[k] extension J y ≃ₐ[Ω] extension (J.map (algebraMap A G)) (g y) :=
  (Algebra.IsPushout.cancelBaseChangeAlg k Ω A G (extension J y)).symm.trans
    ((extensionBaseChangeEquiv g J hm heq hy hp hH hF he hi hi').restrictScalars Ω)

set_option backward.isDefEq.respectTransparency false in
/-- Extension from the arithmetic factor is exactly the chart map on the
old coordinates, even when the geometric coefficient ring grows. -/
theorem geometricChartEquiv_comp_includeRight :
    (geometricChartEquiv (k := k) (Ω := Ω) g J hm heq hy hp hH hF he hi hi').toRingHom.comp
      (Algebra.TensorProduct.includeRight : extension J y →ₐ[k] Ω ⊗[k] extension J y).toRingHom =
      extensionCoeffMap (S := G) g J y := by
  ext1 b
  apply Subtype.ext
  change ((extensionBaseChangeEquiv g J hm heq hy hp hH hF he hi hi')
    ((Algebra.IsPushout.cancelBaseChangeAlg k Ω A G (extension J y)).symm (1 ⊗ₜ[k] b)) : L) = _
  rw [Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul, map_one, extensionBaseChangeEquiv_tmul,
    one_smul, extensionCoeffMap_apply]


end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
