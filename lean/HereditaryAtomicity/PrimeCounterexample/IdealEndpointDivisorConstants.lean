import HereditaryAtomicity.AffinePerfection.RelativelyClosedBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Normality of the divisor normalization after extending its full constant field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorConstants

open Polynomial Algebra
open scoped TensorProduct Polynomial

variable {C N L E : Type*} [Field C] [CommRing N] [IsDomain N] [Algebra C N]
    [Field L] [Algebra C L] [Algebra N L] [IsScalarTower C N L] [IsFractionRing N L]
    [Field E] [Algebra C E]

/-- Relative algebraic closure of the constant field ensures that the scalar
extension of an affine domain embeds in a field. -/
theorem tensor_domain (C N L E : Type*) [Field C] [CommRing N] [IsDomain N] [Algebra C N]
    [Field L] [Algebra C L] [Algebra N L] [IsScalarTower C N L] [IsFractionRing N L]
    [Field E] [Algebra C E] [Algebra.IsSeparable C E]
    (hC : ∀ x : L, IsAlgebraic C x → x ∈ Set.range (algebraMap C L)) : IsDomain (N ⊗[C] E) := by
  have hfld := AffinePerfection.isField_tensorProduct_of_relativelyClosed_of_isSeparable (E := E) hC
  have := hfld.isDomain
  let f := IsScalarTower.toAlgHom C N L
  let g := Algebra.TensorProduct.map f (AlgHom.id C E)
  have hi : Function.Injective g := Module.Flat.rTensor_preserves_injective_linearMap (M := E)
    f.toLinearMap (IsFractionRing.injective N L)
  exact hi.isDomain g

private theorem finite_normal [IsIntegrallyClosed N] [Algebra.IsSeparable C E] [Module.Finite C E]
    (hC : ∀ x : L, IsAlgebraic C x → x ∈ Set.range (algebraMap C L)) :
    IsIntegrallyClosed (N ⊗[C] E) := by
  have := tensor_domain C N L E hC
  have := Algebra.FormallyEtale.of_isSeparable C E
  have : Algebra.Etale C E := ⟨inferInstance,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact MixedNormality.isIntegrallyClosed_of_etale N _

/-- Integrality of a fraction only involves finitely many coordinates, namely
its numerator and denominator and the coefficients of its monic equation. -/
private theorem normal_of_finite_subsets {R T : Type*} [CommRing R] [CommRing T]
    [IsDomain T] [Algebra R T]
    (H : ∀ s : Finset T, ∃ D : Subalgebra R T, IsIntegrallyClosed D ∧ ∀ z ∈ s, z ∈ D) :
    IsIntegrallyClosed T := by
  classical
  apply (isIntegrallyClosed_iff (FractionRing T)).mpr
  rintro x ⟨p,hp,hx⟩
  obtain ⟨u,v,_,huv⟩ := IsFractionRing.div_surjective T x
  obtain ⟨D,hD,hd⟩ := H ({u,v} ∪ p.coeffs)
  let u' : D := ⟨u,hd u (by simp)⟩
  let v' : D := ⟨v,hd v (by simp)⟩
  let ι := D.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  obtain ⟨q,hq⟩ : ∃ q : D[X], q.map ι = p := by
    apply p.mem_lifts.mp
    apply p.lifts_iff_coeffs_subset_range.mpr
    intro a ha
    exact ⟨⟨a,hd a (Finset.mem_union_right _ ha)⟩,rfl⟩
  let j := (algebraMap T (FractionRing T)).comp ι
  have hj : Function.Injective j := (IsFractionRing.injective T _).comp hi
  let σ : FractionRing D →+* FractionRing T := IsFractionRing.lift hj
  have hσ (a : D) : σ (algebraMap D _ a) = j a := IsFractionRing.lift_algebraMap hj a
  let z := algebraMap D (FractionRing D) u' / algebraMap D _ v'
  have hz : σ z = x := by
    rw [show z = _ / _ from rfl,map_div₀,hσ,hσ]
    exact huv
  have hzint : IsIntegral D z := by
    refine ⟨q,monic_of_injective hi (hq.symm ▸ hp),?_⟩
    apply σ.injective
    have hcomp : (algebraMap T (FractionRing T)).comp ι = σ.comp (algebraMap D (FractionRing D)) :=
      RingHom.ext fun a => (hσ a).symm
    change σ (aeval z q) = σ 0
    rw [Polynomial.map_aeval_eq_aeval_map hcomp,hz,hq,map_zero]
    exact hx
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (FractionRing D)).mp hD hzint
  exact ⟨ι a,(hσ a).symm.trans ((congrArg σ ha).trans hz)⟩

omit [IsDomain N] in
private theorem baseChange_mono {D D' : Subalgebra C E} (h : D ≤ D') :
    D.baseChange N ≤ D'.baseChange N := by
  rintro z ⟨x,rfl⟩
  let f := Subalgebra.inclusion h
  refine ⟨Algebra.TensorProduct.map (AlgHom.id N N) f x, ?_⟩
  change ((Algebra.TensorProduct.map (AlgHom.id N N) D'.val).comp
    (Algebra.TensorProduct.map (AlgHom.id N N) f)) x = _
  rw [← Algebra.TensorProduct.map_comp]
  rfl

/-- Extending the full constants of a normal divisor to any separable
algebraic extension preserves integrality and integral closure. In particular,
the assertion applies to every algebraic extension of perfect constants. -/
theorem normalDomain (C N L E : Type*) [Field C] [CommRing N] [IsDomain N] [Algebra C N]
    [IsIntegrallyClosed N] [Field L] [Algebra C L] [Algebra N L] [IsScalarTower C N L]
    [IsFractionRing N L] [Field E] [Algebra C E] [Algebra.IsSeparable C E]
    (hC : ∀ x : L, IsAlgebraic C x → x ∈ Set.range (algebraMap C L)) :
    IsDomain (E ⊗[C] N) ∧ IsIntegrallyClosed (E ⊗[C] N) := by
  classical
  have := tensor_domain C N L E hC
  have hn : IsIntegrallyClosed (N ⊗[C] E) := by
    apply normal_of_finite_subsets (R := N)
    intro s
    have hex : ∃ D : Subalgebra C E, D.FG ∧ ∀ z ∈ s, z ∈ D.baseChange N := by
      induction s using Finset.induction_on with
      | empty => exact ⟨⊥,Subalgebra.fg_bot,by simp⟩
      | insert a s _ ih =>
        obtain ⟨D,hD,hs⟩ := ih
        obtain ⟨D',hD',ha⟩ := exists_fg_and_mem_baseChange a
        refine ⟨D ⊔ D',hD.sup hD',?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact baseChange_mono le_sup_right ha
        · exact baseChange_mono le_sup_left (hs _ hz)
    obtain ⟨D,hD,hs⟩ := hex
    have : Algebra.IsIntegral C D := ⟨fun a => (isIntegral_algHom_iff D.val Subtype.val_injective).mp
      (Algebra.IsSeparable.isIntegral C (a:E))⟩
    have : Algebra.FiniteType C D := D.fg_iff_finiteType.mp hD
    have : Module.Finite C D := Algebra.IsIntegral.finite
    let : Field D := (isField_of_isIntegral_of_isField' (R := C) (S := D) (Field.toIsField _)).toField
    have : Algebra.IsSeparable C D := Algebra.isSeparable_tower_bot_of_isSeparable C D E
    have := finite_normal (N := N) (E := D) hC
    let f := Algebra.TensorProduct.map (AlgHom.id N N) D.val
    have hi : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap (M := N)
      D.val.toLinearMap Subtype.val_injective
    exact ⟨D.baseChange N,IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective f hi).toRingEquiv,hs⟩
  let e := Algebra.TensorProduct.comm C E N
  exact ⟨e.injective.isDomain e,IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- The relative-closure hypothesis holds for the intrinsic constant field
of the divisor function field. -/
theorem full_constants_closed (k K : Type*) [Field k] [Field K] [Algebra k K]
    (x : K) (hx : IsAlgebraic (algebraicClosure k K) x) :
    x ∈ Set.range (algebraMap (algebraicClosure k K) K) := by
  exact IntermediateField.mem_bot.mp ((algebraicClosure.algebraicClosure_eq_bot k K) ▸
    (mem_algebraicClosure_iff.mpr hx))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorConstants
