import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import HereditaryAtomicity.PrimeCounterexample.MixedNormality

/-! # Descent of a marked ideal through an extension of constants

A ring equivalence between the geometric tensor and a realized chart transports
the fixed and evolving ideals. Faithful flatness contracts them to the
arithmetic chart and descends integral closedness.
-/

noncomputable section
open scoped TensorProduct

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

theorem radical_of_faithfullyFlat_map (I : Ideal A)
    (h : (I.map (algebraMap A B)).IsRadical) : I.IsRadical := by
  rw [← I.comap_map_eq_self_of_faithfullyFlat (B := B)]
  exact h.comap _

/-- Transport a radical ideal on a model back along its identifying equivalence. -/
theorem radical_of_equiv_map {C : Type*} [CommRing C] (e : A ≃+* C) (I : Ideal A)
    (h : (I.map e.toRingHom).IsRadical) : I.IsRadical := by
  have h' := h.comap e.toRingHom
  rwa [I.comap_map_of_bijective e.toRingHom e.bijective] at h'

section Constants

variable {k Ω U G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommRing U] [CommRing G]
    [Algebra k U] [Algebra Ω G]

/-- Normality of the realized geometric chart implies normality of the literal
arithmetic algebra. The algebraic closure is needed only when testing all
algebraic field extensions at once. -/
theorem normalDomain_of_geometric_equiv (e : Ω ⊗[k] U ≃ₐ[Ω] G) [IsDomain G]
    [IsIntegrallyClosed G] : IsDomain U ∧ IsIntegrallyClosed U := by
  let f := (Algebra.TensorProduct.comm k U Ω).toRingEquiv.trans e.toRingEquiv
  let : IsDomain (U ⊗[k] Ω) := f.injective.isDomain _
  let : IsIntegrallyClosed (U ⊗[k] Ω) := IsIntegrallyClosed.of_equiv f.symm
  exact MixedNormality.normalDomain_of_faithfullyFlat U (U ⊗[k] Ω)

/-- The arithmetic ideal is radical whenever its extension to the realized
geometric chart is radical. -/
theorem radical_of_geometric_equiv (e : Ω ⊗[k] U ≃ₐ[Ω] G) (I : Ideal U)
    (h : (I.map (e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : U →ₐ[k] Ω ⊗[k] U).toRingHom)).IsRadical) :
    I.IsRadical := by
  let f := (Algebra.TensorProduct.comm k U Ω).toRingEquiv.trans e.toRingEquiv
  have hf : f.toRingHom.comp (algebraMap U (U ⊗[k] Ω)) =
      e.toRingHom.comp (Algebra.TensorProduct.includeRight : U →ₐ[k] Ω ⊗[k] U).toRingHom :=
    RingHom.ext (fun _ => rfl)
  apply radical_of_faithfullyFlat_map (B := U ⊗[k] Ω) I
  apply radical_of_equiv_map f
  rwa [Ideal.map_map, hf]

/-- An ideal which is reduced in a geometric realization stays reduced
after every algebraic extension of the old constants, finite or infinite. -/
theorem radical_after_algebraic_constants_of_equiv [IsAlgClosed Ω]
    (e : Ω ⊗[k] U ≃ₐ[Ω] G) (I : Ideal U)
    (h : (I.map (e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : U →ₐ[k] Ω ⊗[k] U).toRingHom)).IsRadical)
    (T : Type*) [Field T] [Algebra k T] [Algebra.IsAlgebraic k T] :
    (I.map (Algebra.TensorProduct.includeRight : U →ₐ[k] T ⊗[k] U).toRingHom).IsRadical := by
  let f : T →ₐ[k] Ω := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (S := T) f.comp_algebraMap.symm
  let d := (Algebra.TensorProduct.cancelBaseChange k T Ω Ω U).trans e
  apply radical_of_geometric_equiv d
  rw [Ideal.map_map]
  have hh : (d.toRingHom.comp (Algebra.TensorProduct.includeRight :
      T ⊗[k] U →ₐ[T] Ω ⊗[T] (T ⊗[k] U)).toRingHom).comp
      (Algebra.TensorProduct.includeRight : U →ₐ[k] T ⊗[k] U).toRingHom =
      e.toRingHom.comp (Algebra.TensorProduct.includeRight : U →ₐ[k] Ω ⊗[k] U).toRingHom := by
    ext1 x
    change e (Algebra.TensorProduct.cancelBaseChange k T Ω Ω U (1 ⊗ₜ[T] (1 ⊗ₜ[k] x))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    rfl
  rwa [hh]

end Constants
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
