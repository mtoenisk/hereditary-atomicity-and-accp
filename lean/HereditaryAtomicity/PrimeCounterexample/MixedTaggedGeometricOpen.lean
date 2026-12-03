import HereditaryAtomicity.PrimeCounterexample.MixedProductDiscriminant
import HereditaryAtomicity.PrimeCounterexample.MixedUniversalMonodromy

/-! # The discriminant open of the universal cubic family -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

open Polynomial MixedTangentLineMap MixedProductDiscriminant
open scoped Polynomial

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]

/-- The four coefficient variables of the cubic. -/
abbrev Coeff (k : Type*) [Field k] := MvPolynomial (Fin 4) k

variable (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

/-- The universal polynomial at each geometric label. -/
abbrev family (i : I) : (Coeff k)[X] := universalTagged (e i) (w i) (h i) slot m n

/-- The coefficient of degree three times the derivative resultant of the joint polynomial. -/
def openParameter : Coeff k :=
  parameter (MvPolynomial.X (3 : Fin 4)) (family e w h slot m n)

abbrev Base := Localization.Away (openParameter e w h slot m n)

/-- The actual labelled polynomials over the principal open. -/
abbrev localized (i : I) : (Base e w h slot m n)[X] :=
  (family e w h slot m n i).map (algebraMap (Coeff k) (Base e w h slot m n))

omit [Fintype I] in
theorem family_monic (hn : 6 < n) (hs : ∀ j, slot j < n) (i : I) :
    (family e w h slot m n i).Monic :=
  (universalTagged_monicOfDegree _ _ _ _ hn hs).monic

theorem localized_monic (hn : 6 < n) (hs : ∀ j, slot j < n) (i : I) :
    (localized e w h slot m n i).Monic :=
  (family_monic e w h slot m n hn hs i).map _

theorem localized_separable (hn : 6 < n) (hs : ∀ j, slot j < n) (i : I) :
    (localized e w h slot m n i).Separable :=
  separable_localized _ _ (family_monic e w h slot m n hn hs) i

/-- Images in the generic coefficient field can be computed before localization. -/
theorem localized_generic_eq
    (φ : Base e w h slot m n →ₐ[Coeff k] FractionRing (Coeff k)) :
    (fun i => (localized e w h slot m n i).map φ.toRingHom) =
      fun i => MixedGenericTaggedAction.genericTagged (e i) (w i) (h i) slot m n := by
  funext i
  rw [localized, Polynomial.map_map]
  have hc : φ.toRingHom.comp (algebraMap (Coeff k) (Base e w h slot m n)) =
      algebraMap (Coeff k) (FractionRing (Coeff k)) := RingHom.ext fun x => φ.commutes x
  exact congrArg (fun f => (family e w h slot m n i).map f) hc

section Geometric

variable [Infinite k] [IsAlgClosed k]
variable (htags : Function.Injective h) (hslot : Function.Injective slot)
  (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n)

include htags hslot hm hn hs in
/-- The discriminant principal open contains the generic point of cubic coefficient space. -/
theorem openParameter_ne_zero : openParameter e w h slot m n ≠ 0 := by
  let K := FractionRing (Coeff k)
  let φ := algebraMap (Coeff k) K
  have hφ := IsFractionRing.injective (Coeff k) K
  apply parameter_ne_zero φ hφ (MvPolynomial.X_ne_zero (3 : Fin 4)) _
    (family_monic e w h slot m n hn fun j => (hs j).2)
  exact universalJoint_separable φ hφ e w h htags slot hslot hm hn hs

include htags hslot hm hn hs in
/-- Restricting to the discriminant open preserves the full action over the generic field. -/
theorem surjective_localized_generic
    (φ : Base e w h slot m n →ₐ[Coeff k] FractionRing (Coeff k)) :
    Function.Surjective (MixedJointSymmetric.jointAction
      (fun i => (localized e w h slot m n i).map φ.toRingHom)) := by
  let acts (F : I → (FractionRing (Coeff k))[X]) := Function.Surjective (MixedJointSymmetric.jointAction F)
  exact (congrArg acts (localized_generic_eq e w h slot m n φ)).mpr
    (MixedUniversalMonodromy.surjective_genericTagged e w h htags slot hslot hm hn hs)

end Geometric

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart
