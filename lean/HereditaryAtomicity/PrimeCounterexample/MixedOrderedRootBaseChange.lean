import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootIntegral
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Scalar extension of the ordered-root chart

The chart of numbered roots commutes with arbitrary scalar extension.
Over an integral base, flatness embeds the chart into its generic fibre.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (P : R[X]) (d : ℕ)

/-- The natural coefficient map sends each ordered root to its counterpart. -/
def chartBaseMap : Chart P d →ₐ[R] Chart (P.map (algebraMap R S)) d :=
  liftUnits (fun i => coord (P.map (algebraMap R S)) d (.inl i))
    (fun i => by rw [← aeval_map_algebraMap S]; exact aeval_root _ i)
    (fun a => IsUnit.of_mul_eq_one _ (difference_mul_inv _ a))

@[simp] theorem chartBaseMap_root (i : Fin d) :
    chartBaseMap S P d (coord P d (.inl i)) = coord (P.map (algebraMap R S)) d (.inl i) :=
  liftUnits_root _ _ _ _

/-- Extension of coefficients respects permutation of the ordered roots. -/
theorem chartBaseMap_relabel (σ : Equiv.Perm (Fin d)) (b : Chart P d) :
    chartBaseMap S P d (relabel P σ b) =
      relabel (P.map (algebraMap R S)) σ (chartBaseMap S P d b) := by
  have h : (chartBaseMap S P d).comp (relabel P σ).toAlgHom =
      ((relabel (P.map (algebraMap R S)) σ).toAlgHom.restrictScalars R).comp
        (chartBaseMap S P d) := by
    apply point_ext
    intro i
    simp
  exact DFunLike.congr_fun h b

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The affine algebra of ordered roots commutes with extension of scalars. -/
def chartBaseChange : S ⊗[R] Chart P d ≃ₐ[S] Chart (P.map (algebraMap R S)) d := by
  let Q := P.map (algebraMap R S)
  let T := Chart Q d
  let u := AlgHom.liftEquiv R S (Chart P d) T (chartBaseMap S P d)
  let inc : Chart P d →ₐ[R] S ⊗[R] Chart P d := Algebra.TensorProduct.includeRight
  let v : T →ₐ[S] S ⊗[R] Chart P d := liftUnits (fun i => inc (coord P d (.inl i)))
    (fun i => by
      rw [show Q = P.map (algebraMap R S) by rfl, aeval_map_algebraMap, aeval_algHom_apply,
        aeval_root, map_zero])
    (fun a => by
      rw [← map_sub]
      exact (IsUnit.of_mul_eq_one _ (difference_mul_inv P a)).map inc.toMonoidHom)
  have hu (i : Fin d) : u (inc (coord P d (.inl i))) = coord Q d (.inl i) := by
    change (AlgHom.liftEquiv R S _ _ (chartBaseMap S P d)) (1 ⊗ₜ[R] _) = _
    simp [Q]
  have hv (i : Fin d) : v (coord Q d (.inl i)) = inc (coord P d (.inl i)) :=
    liftUnits_root _ _ _ _
  apply AlgEquiv.ofAlgHom u v
  · exact point_ext (fun i => (congrArg u (hv i)).trans (hu i))
  · apply Algebra.TensorProduct.ext_ring
    apply point_ext (P := P) (d := d) (A := S ⊗[R] Chart P d)
      (f := ((v.comp u).restrictScalars R).comp inc) (g := inc)
    exact fun i => (congrArg v (hu i)).trans (hv i)

@[simp] theorem chartBaseChange_root (i : Fin d) :
    chartBaseChange S P d (1 ⊗ₜ[R] coord P d (.inl i)) =
      coord (P.map (algebraMap R S)) d (.inl i) := by
  simp [chartBaseChange, AlgEquiv.ofAlgHom_apply]

/-- For a flat chart, an injective base extension embeds the original root algebra. -/
theorem chartBaseMap_injective [Module.Flat R (Chart P d)] (h : Function.Injective (algebraMap R S)) :
    Function.Injective (chartBaseMap S P d) := by
  let inc : Chart P d →ₐ[R] S ⊗[R] Chart P d := Algebra.TensorProduct.includeRight
  have he : ((chartBaseChange S P d).toAlgHom.restrictScalars R).comp inc = chartBaseMap S P d := by
    apply point_ext
    intro i
    exact (chartBaseChange_root S P d i).trans (chartBaseMap_root S P d i).symm
  rw [← he]
  exact (chartBaseChange S P d).injective.comp (Algebra.TensorProduct.includeRight_injective h)

/-- A monic separable polynomial over a domain has integral total frame chart
whenever its chart over the fraction field is integral. -/
theorem chart_isDomain_of_generic [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (hm : P.Monic) (hs : P.Separable)
    (hgen : IsDomain (Chart (P.map (algebraMap R K)) d)) : IsDomain (Chart P d) := by
  have : Algebra.Etale R (Chart P d) := chart_etale hm hs d
  exact (chartBaseMap_injective K P d (IsFractionRing.injective R K)).isDomain
    (chartBaseMap K P d).toRingHom

/-- Full symmetric monodromy at the generic point makes the total ordered-root
chart over the separable locus a domain. -/
theorem chart_isDomain_of_full_generic_action [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (hm : P.Monic) (hs : P.Separable)
    (hfull : let Q := P.map (algebraMap R K)
      Function.Surjective (MulAction.toPermHom Q.Gal (Q.rootSet Q.SplittingField))) :
    IsDomain (Chart P P.natDegree) := by
  apply chart_isDomain_of_generic P P.natDegree K hm hs
  have h := (chart_isField_of_full_splitting_action (hm.map (algebraMap R K)) hs.map hfull).isDomain
  rwa [hm.natDegree_map] at h

end HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra
