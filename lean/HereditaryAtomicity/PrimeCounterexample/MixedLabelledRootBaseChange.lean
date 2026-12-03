import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootFaithful
import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedDimension
import Mathlib.RingTheory.IsTensorProduct

/-!
# Scalar extension and generic monodromy for the labelled root chart

Each labelled frame commutes with a scalar extension preserving its degree.
Their simultaneous coordinate algebra therefore commutes with the same
extension. Over a domain, full joint monodromy at its fraction field gives
integrality of the total chart on the separable locus.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra

open Polynomial
open scoped TensorProduct

variable {ι R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (P : ι → R[X])

/-- The family after extension of its coefficients. -/
abbrev mappedFamily (i : ι) := (P i).map (algebraMap R S)

variable (hdeg : ∀ i, (mappedFamily S P i).natDegree = (P i).natDegree)

/-- The scalar extension of one labelled factor, with its number of roots transported. -/
def factorBaseChange (i : ι) : S ⊗[R] Factor P i ≃ₐ[S] Factor (mappedFamily S P) i := by
  change _ ≃ₐ[S] MixedOrderedRootAlgebra.Chart (mappedFamily S P i) (mappedFamily S P i).natDegree
  rw [hdeg i]
  exact MixedOrderedRootAlgebra.chartBaseChange S (P i) (P i).natDegree

/-- Extend coefficients in each labelled frame at once. -/
def chartBaseMap : Chart P →ₐ[R] Chart (mappedFamily S P) :=
  lift P fun i =>
    (AlgHom.liftEquiv R S (Factor P i) _).symm
      ((includeFactor (mappedFamily S P) i).comp (factorBaseChange S P hdeg i).toAlgHom)

theorem chartBaseMap_include (i : ι) (x : Factor P i) :
    chartBaseMap S P hdeg (includeFactor P i x) =
      includeFactor (mappedFamily S P) i (factorBaseChange S P hdeg i (1 ⊗ₜ[R] x)) := by
  let fs (j : ι) : Factor P j →ₐ[R] Chart (mappedFamily S P) :=
    (AlgHom.liftEquiv R S (Factor P j) _).symm
      ((includeFactor (mappedFamily S P) j).comp (factorBaseChange S P hdeg j).toAlgHom)
  exact DFunLike.congr_fun (lift_comp_includeFactor P fs i) x

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Simultaneous ordered-root charts commute with degree-preserving scalar extension. -/
def chartBaseChange : S ⊗[R] Chart P ≃ₐ[S] Chart (mappedFamily S P) := by
  let Q := mappedFamily S P
  let T := S ⊗[R] Chart P
  let u := AlgHom.liftEquiv R S (Chart P) (Chart Q) (chartBaseMap S P hdeg)
  let inc : Chart P →ₐ[R] T := Algebra.TensorProduct.includeRight
  let e (i : ι) := factorBaseChange S P hdeg i
  let vi (i : ι) := (AlgHom.liftEquiv R S (Factor P i) T (inc.comp (includeFactor P i))).comp
    (e i).symm.toAlgHom
  let v : Chart Q →ₐ[S] T := lift Q (B := T) vi
  have hu (i : ι) (x : Factor P i) :
      u (inc (includeFactor P i x)) = includeFactor Q i (e i (1 ⊗ₜ[R] x)) := by
    change (AlgHom.liftEquiv R S _ _ (chartBaseMap S P hdeg)) (1 ⊗ₜ[R] _) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact chartBaseMap_include S P hdeg i x
  have hv (i : ι) (x : Factor P i) :
      v (includeFactor Q i (e i (1 ⊗ₜ[R] x))) = inc (includeFactor P i x) := by
    have H := DFunLike.congr_fun (lift_comp_includeFactor Q (B := T) vi i) (e i (1 ⊗ₜ[R] x))
    change v (includeFactor Q i (e i (1 ⊗ₜ[R] x))) = vi i (e i (1 ⊗ₜ[R] x)) at H
    rw [H]
    simp [vi]
  apply AlgEquiv.ofAlgHom u v
  · apply point_ext Q
    intro i
    apply (AlgHom.cancel_right (f := (e i).toAlgHom) (e i).surjective).mp
    apply Algebra.TensorProduct.ext_ring
    exact AlgHom.ext fun x => (congrArg u (hv i x)).trans (hu i x)
  · apply Algebra.TensorProduct.ext_ring
    apply point_ext P (B := T) (f := ((v.comp u).restrictScalars R).comp inc) (g := inc)
    intro i
    exact AlgHom.ext fun x => (congrArg v (hu i x)).trans (hv i x)

@[simp] theorem chartBaseChange_tmul_one (b : Chart P) :
    chartBaseChange S P hdeg (1 ⊗ₜ[R] b) = chartBaseMap S P hdeg b := by
  simp [chartBaseChange, AlgEquiv.ofAlgHom_apply]

section ConstantComparison

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

/-- Extending a constant ring in a parameter family gives the labelled chart over
the corresponding base extension of the parameter ring. -/
def chartConstantBaseChange (k l : Type*) [CommRing k] [CommRing l] [Algebra k l]
    [Algebra k R] [Algebra k S] [Algebra l S] [IsScalarTower k R S] [IsScalarTower k l S]
    [Algebra.IsPushout k l R S] [Algebra k (Chart P)] [IsScalarTower k R (Chart P)] :
    l ⊗[k] Chart P ≃ₐ[l] Chart (mappedFamily S P) :=
  (Algebra.IsPushout.cancelBaseChangeAlg k l R S (Chart P)).symm.trans
    ((chartBaseChange S P hdeg).restrictScalars l)

/-- On parameter values, the comparison uses the structural homomorphism of the extension. -/
theorem chartConstantBaseChange_parameter (k l : Type*) [CommRing k] [CommRing l] [Algebra k l]
    [Algebra k R] [Algebra k S] [Algebra l S] [IsScalarTower k R S] [IsScalarTower k l S]
    [Algebra.IsPushout k l R S] [Algebra k (Chart P)] [IsScalarTower k R (Chart P)] (a : R) :
    chartConstantBaseChange S P hdeg k l (1 ⊗ₜ[k] algebraMap R (Chart P) a) =
      algebraMap S (Chart (mappedFamily S P)) (algebraMap R S a) := by
  change chartBaseChange S P hdeg
    ((Algebra.IsPushout.cancelBaseChangeAlg k l R S (Chart P)).symm (1 ⊗ₜ[k] _)) = _
  rw [Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul, map_one, chartBaseChange_tmul_one,
    AlgHom.commutes, IsScalarTower.algebraMap_apply R S (Chart (mappedFamily S P))]

section Constants

variable {k l A B : Type*} [Field k] [Field l] [Algebra k l] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra l B] [IsScalarTower k l B]

/-- Parameter coefficients inside a chosen algebra presenting the change of constants. -/
def coefficientHom (e : l ⊗[k] A ≃ₐ[l] B) : A →ₐ[k] B :=
  (e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight

/-- Transport a labelled chart using an explicit presentation of the scalar-extended
parameter ring and a factorwise identity of polynomials. -/
def chartConstantBaseChangeOfEquiv (e : l ⊗[k] A ≃ₐ[l] B) (F : ι → A[X]) (G : ι → B[X])
    [Algebra k (Chart F)] [IsScalarTower k A (Chart F)]
    (hG : ∀ i, (F i).map (coefficientHom e).toRingHom = G i) : l ⊗[k] Chart F ≃ₐ[l] Chart G := by
  let f := coefficientHom e
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun r => (f.commutes r).symm)
  have : Algebra.IsPushout k l A B := ⟨IsBaseChange.of_equiv e.toLinearEquiv (fun _ => rfl)⟩
  have hf : Function.Injective f := e.injective.comp <|
    Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap k l).injective
  have hd (i : ι) : (mappedFamily B F i).natDegree = (F i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective hf (F i)
  have hfamily : mappedFamily B F = G := funext hG
  rw [← hfamily]
  exact chartConstantBaseChange B F hd k l

/-- The transported comparison sends a parameter through the specified base equivalence. -/
theorem chartConstantBaseChangeOfEquiv_parameter (e : l ⊗[k] A ≃ₐ[l] B) (F : ι → A[X]) (G : ι → B[X])
    [Algebra k (Chart F)] [IsScalarTower k A (Chart F)]
    (hG : ∀ i, (F i).map (coefficientHom e).toRingHom = G i) (a : A) :
    chartConstantBaseChangeOfEquiv e F G hG (1 ⊗ₜ[k] algebraMap A (Chart F) a) =
      algebraMap B (Chart G) (e (1 ⊗ₜ[k] a)) := by
  have hfamily : (fun i => (F i).map (coefficientHom e).toRingHom) = G := funext hG
  subst G
  let f := coefficientHom e
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun r => (f.commutes r).symm)
  have : Algebra.IsPushout k l A B := ⟨IsBaseChange.of_equiv e.toLinearEquiv (fun _ => rfl)⟩
  have hf : Function.Injective f := e.injective.comp <|
    Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap k l).injective
  have hd (i : ι) : (mappedFamily B F i).natDegree = (F i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective hf (F i)
  exact chartConstantBaseChange_parameter B F hd k l a

end Constants

end ConstantComparison

/-- An injective scalar extension embeds a flat labelled root chart into its base change. -/
theorem chartBaseMap_injective [Module.Flat R (Chart P)] (h : Function.Injective (algebraMap R S)) :
    Function.Injective (chartBaseMap S P hdeg) := by
  intro x y e
  apply Algebra.TensorProduct.includeRight_injective (B := Chart P) h
  apply (chartBaseChange S P hdeg).injective
  exact (chartBaseChange_tmul_one S P hdeg x).trans (e.trans (chartBaseChange_tmul_one S P hdeg y).symm)

/-- The common discriminant open is defined by inverting the product of the
resultants of the labelled polynomials with their derivatives. -/
def jointResultant [Fintype ι] : R := ∏ i, (P i).resultant (P i).derivative

/-- Every labelled polynomial becomes separable on the common resultant open. -/
theorem separable_away_jointResultant [Fintype ι] (hm : ∀ i, (P i).Monic) (i : ι) :
    (mappedFamily (Localization.Away (jointResultant P)) P i).Separable := by
  let S := Localization.Away (jointResultant P)
  let f := algebraMap R S
  apply MixedOrderedRootAlgebra.separable_map_of_resultant_unit (hm i) f
  apply isUnit_of_dvd_unit _ (IsLocalization.Away.algebraMap_isUnit (S := S) (jointResultant P))
  exact map_dvd f (Finset.dvd_prod_of_mem (fun j => (P j).resultant (P j).derivative) (Finset.mem_univ i))

/-- The actual labelled cover of the common resultant open is finite étale. -/
theorem chart_finite_etale_away_jointResultant [Fintype ι] (hm : ∀ i, (P i).Monic) :
    let S := Localization.Away (jointResultant P)
    let Q := mappedFamily S P
    Module.Finite S (Chart Q) ∧ Algebra.Etale S (Chart Q) := by
  let S := Localization.Away (jointResultant P)
  let Q := mappedFamily S P
  have hQ (i : ι) : (Q i).Monic := (hm i).map _
  exact ⟨chart_finite Q hQ (separable_away_jointResultant P hm),
    chart_etale Q hQ (separable_away_jointResultant P hm)⟩

/-- The labelled separable cover over an base has the same Krull dimension
as its parameter ring. -/
theorem chart_ringKrullDim [Finite ι] (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, (P i).Separable) : ringKrullDim R = ringKrullDim (Chart P) := by
  have : Module.Finite R (Chart P) := chart_finite P hm hs
  exact ringKrullDim_eq_of_integral_injective (algebraMap R (Chart P))
    (chart_algebraMap_injective P hm hs) (algebraMap_isIntegral_iff.mpr inferInstance)

variable [Fintype ι] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- A full joint permutation action over the fraction field makes the entire
simultaneous frame chart over the monic separable parameter family integral. -/
theorem chart_isDomain_of_full_generic_action (hm : ∀ i, (P i).Monic) (hs : ∀ i, (P i).Separable)
    (hfull : let Q := mappedFamily K P
      let E := (∏ i, Q i).SplittingField
      Function.Surjective (fun (σ : E ≃ₐ[K] E) i => MulAction.toPermHom (E ≃ₐ[K] E) ((Q i).rootSet E) σ)) :
    IsDomain (Chart P) := by
  let Q := mappedFamily K P
  have : Algebra.Etale R (Chart P) := chart_etale P hm hs
  have : IsDomain (Chart Q) := (chart_isField_of_joint_splitting_action Q
    (fun i => (hm i).map _) (fun i => (hs i).map) hfull).isDomain
  let hd (i : ι) := (hm i).natDegree_map (algebraMap R K)
  exact (chartBaseMap_injective K P hd (IsFractionRing.injective R K)).isDomain
    (chartBaseMap K P hd).toRingHom

end HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra
