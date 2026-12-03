import HereditaryAtomicity.PrimeCounterexample.RadicialReturn
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Field-valued tests for prime contraction

The affine form of universal injectivity identifies uniqueness of field-valued
lifts with a property of the map on spectra. For a finite-type tensor square,
one algebraically closed field suffices to test all field-valued lifts.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

variable {R B : Type u} [CommRing R] [CommRing B]

/-- The field-point formulation of universal injectivity for an affine morphism,
written directly in terms of ring homomorphisms. -/
theorem universallyInjective_spec_iff_field_points (i : R →+* B) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom i)) ↔
      ∀ (K : Type u) [Field K] (f g : B →+* K), f.comp i = g.comp i → f = g := by
  refine ((tfae_universallyInjective (Spec.map (CommRingCat.ofHom i))).out 1 2).trans ?_
  constructor
  · intro h K _ f g heq
    have hmaps :
        Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom i) =
          Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom i) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun t : R →+* K => Spec.map (CommRingCat.ofHom t)) heq
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h K hmaps))
  · intro h K _ φ ψ heq
    obtain ⟨f, rfl⟩ := Spec.map_surjective φ
    obtain ⟨g, rfl⟩ := Spec.map_surjective ψ
    dsimp only at heq
    rw [← Spec.map_comp, ← Spec.map_comp] at heq
    exact congrArg Spec.map (CommRingCat.hom_ext <| h K f.hom g.hom
      (congrArg CommRingCat.Hom.hom (Spec.map_injective heq)))

/-- Universal point separation implies uniqueness of a prime above each prime. -/
theorem injective_comap_of_field_points (i : R →+* B)
    (h : ∀ (K : Type u) [Field K] (f g : B →+* K), f.comp i = g.comp i → f = g) :
    Function.Injective (PrimeSpectrum.comap i) := by
  let hUI := (universallyInjective_spec_iff_field_points i).mpr h
  exact Scheme.Hom.injective (Spec.map (CommRingCat.ofHom i))

variable [Algebra R B]

/-- Nilpotence of the relative diagonal difference forces equality of two
evaluations in every field, without any finiteness hypothesis. -/
theorem field_points_agree_of_nilpotent_diagonal (b : B)
    (hb : IsNilpotent (Algebra.TensorProduct.includeLeftSubRight R B b))
    {K : Type*} [Field K] (f g : B →+* K)
    (hbase : f.comp (algebraMap R B) = g.comp (algebraMap R B)) : f b = g b := by
  let : Algebra R K := (f.comp (algebraMap R B)).toAlgebra
  let F : B →ₐ[R] K := ⟨f, fun _ => rfl⟩
  let G : B →ₐ[R] K := ⟨g, fun x => (RingHom.congr_fun hbase x).symm⟩
  let point := Algebra.TensorProduct.lift F G (fun _ _ => Commute.all ..)
  have hz := (hb.map point.toRingHom).eq_zero
  simpa [point, Algebra.TensorProduct.includeLeftSubRight_apply, F, G,
    sub_eq_zero] using hz

/-- If the tensor square is of finite type over a field, then equality of
geometric points over one algebraically closed extension detects equality of
points over any field. -/
theorem field_points_unique_of_geometric_points
    (k Ω : Type*) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k (B ⊗[R] B)] [Algebra.FiniteType k (B ⊗[R] B)]
    (h : ∀ f g : B →+* Ω, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f = g)
    {K : Type*} [Field K] (f g : B →+* K)
    (hbase : f.comp (algebraMap R B) = g.comp (algebraMap R B)) : f = g := by
  ext b
  exact field_points_agree_of_nilpotent_diagonal b
    (isNilpotent_diagonal_of_geometric_points k Ω b (fun s t hst =>
      RingHom.congr_fun (h s t hst) b)) f g hbase

end HereditaryAtomicity.PrimeCounterexample
