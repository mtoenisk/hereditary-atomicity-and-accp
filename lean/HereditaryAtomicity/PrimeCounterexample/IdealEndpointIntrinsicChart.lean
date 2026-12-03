import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChartBaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! # The selected ratio chart inside its own fraction field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

variable {A B E U : Type*} [CommRing A] [CommRing B] [IsDomain B] [Field E] [Field U]
  [Algebra A B] [Algebra A E] [Algebra A U]

/-- Embedding the ambient field preserves all the generators a/y as well as y. -/
theorem map_extension (f : E →ₐ[A] U) (J : Ideal A) (y : E) :
    (extension J y).map f = extension J (f y) := by
  rw [extension, extension, AlgHom.map_adjoin]
  congr 1
  rw [generators, generators, Set.image_insert_eq, Set.image_image]
  congr 2
  funext a
  simp only [map_div₀, f.commutes]

variable [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]

/-- Reconstruct the same affine component over its original coefficient ring,
inside its own fraction field. This puts the integer-valued pole on the field
where the signed-basis estimates are applied. -/
def intrinsicChartEquiv (g : B →ₐ[A] U) (hg : Function.Injective g) (J : Ideal A) (y : B)
    (gen : g.range = extension J (g y)) :
    extension J (algebraMap B E y) ≃ₐ[A] B := by
  let f : E →ₐ[A] U := IsFractionRing.liftAlgHom hg
  let T := extension J (algebraMap B E y)
  have fy : f (algebraMap B E y) = g y := IsFractionRing.lift_algebraMap hg _
  have hr : T.map f = g.range := (map_extension f J _).trans ((congrArg (extension J) fy).trans gen.symm)
  exact ((T.equivMapOfInjective f f.injective).trans (Subalgebra.equivOfEq _ _ hr)).trans
    (AlgEquiv.ofInjective g hg).symm

omit [IsDomain B] in
/-- The comparison is the identity on elements of the fraction field. -/
theorem intrinsicChartEquiv_coe (g : B →ₐ[A] U) (hg : Function.Injective g) (J : Ideal A)
    (y : B) (gen : g.range = extension J (g y)) (z : extension J (algebraMap B E y)) :
    algebraMap B E (intrinsicChartEquiv g hg J y gen z) = z := by
  let f : E →ₐ[A] U := IsFractionRing.liftAlgHom hg
  apply f.injective
  change f (algebraMap B E _) = f (z : E)
  rw [show ∀ b : B, f (algebraMap B E b) = g b from fun _ => IsFractionRing.lift_algebraMap hg _]
  exact congrArg Subtype.val ((AlgEquiv.ofInjective g hg).apply_symm_apply _)

omit [IsDomain B] in
@[simp] theorem intrinsicChartEquiv_ratio (g : B →ₐ[A] U) (hg : Function.Injective g) (J : Ideal A)
    (y : B) (gen : g.range = extension J (g y)) :
    intrinsicChartEquiv (E := E) g hg J y gen (ratio J (algebraMap B E y)) = y :=
  IsFractionRing.injective B E (intrinsicChartEquiv_coe g hg J y gen _)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
