import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootEtale
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integrality of the ordered-root chart from full monodromy

Every field factor of a finite étale algebra embeds into an algebraic closure.
Consequently, a point through which every geometric point factors is injective.
On the ordered-root algebra, surjectivity of the Galois permutation action
gives this factorization by comparing frames in a common splitting field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra

open Polynomial

variable {k A L Ω : Type*} [Field k] [CommRing A] [Field L] [Field Ω]
  [Algebra k A] [Algebra k L] [Algebra k Ω]

/-- Finite étale algebras embed in a field-valued point through which all
geometric points factor. -/
theorem etale_injective_of_factors [Algebra.Etale k A] [IsAlgClosed Ω] (f : A →ₐ[k] L)
    (h : ∀ g : A →ₐ[k] Ω, ∃ j : L →ₐ[k] Ω, g = j.comp f) :
    Function.Injective f := by
  obtain ⟨ι, _, F, hF, hA, e, hsep⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k A).mp inferInstance
  intro a b hab
  apply e.injective
  funext i
  have : Module.Finite k (F i) := (hsep i).1
  let j : F i →ₐ[k] Ω := IsAlgClosed.lift
  let g := j.comp ((Pi.evalAlgHom k F i).comp e.toAlgHom)
  obtain ⟨t, ht⟩ := h g
  apply j.injective
  change g a = g b
  rw [ht]
  exact congrArg t hab

/-- A finite étale algebra with a single orbit of geometric points is a field,
in the equivalent form that all geometric points factor through one field fibre. -/
theorem etale_isField_of_factors [Algebra.Etale k A] [IsAlgClosed Ω] (f : A →ₐ[k] L)
    (h : ∀ g : A →ₐ[k] Ω, ∃ j : L →ₐ[k] Ω, g = j.comp f) : IsField A := by
  have : IsDomain A := (etale_injective_of_factors f h).isDomain f.toRingHom
  have := Algebra.FormallyUnramified.finite_of_free k A
  exact isField_of_isIntegral_of_isField' (R := k) (Field.toIsField k)

/-- Transitivity of the absolute Galois action on the nonempty geometric
fibre of a finite étale algebra forces that algebra to be a field. -/
theorem etale_isField_of_transitive_points [Algebra.Etale k A] [IsAlgClosed Ω]
    (f : A →ₐ[k] Ω) (h : ∀ g : A →ₐ[k] Ω, ∃ σ : Ω ≃ₐ[k] Ω, g = σ.toAlgHom.comp f) :
    IsField A :=
  etale_isField_of_factors (Ω := Ω) f fun g => by
    obtain ⟨σ, hσ⟩ := h g
    exact ⟨σ.toAlgHom, hσ⟩

variable {P : k[X]}

/-- A field embedding identifies the roots in a splitting field with the roots
in the target field. -/
def rootsAlong (hL : (P.map (algebraMap k L)).Splits) (j : L →ₐ[k] Ω) :
    P.rootSet L ≃ P.rootSet Ω :=
  Equiv.ofBijective (fun x => ⟨j x, rootSet_mapsTo j x.property⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (j.injective (congrArg Subtype.val h))
    · intro y
      have hy : (y : Ω) ∈ j '' P.rootSet L := by rw [hL.image_rootSet j]; exact y.property
      obtain ⟨x, hx, e⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩

/-- The permutation comparing a reference frame in a splitting field with
a second frame in an overfield. -/
def frameComparison (hm : P.Monic) (hs : P.Separable)
    (hL : (P.map (algebraMap k L)).Splits) (hΩ : (P.map (algebraMap k Ω)).Splits)
    (j : L →ₐ[k] Ω) (f : Chart P P.natDegree →ₐ[k] L) (g : Chart P P.natDegree →ₐ[k] Ω) :
    Equiv.Perm (P.rootSet L) :=
  (pointsEquivFrames hm hs.map hL f).symm.trans
    ((pointsEquivFrames hm hs.map hΩ g).trans (rootsAlong hL j).symm)

/-- A field automorphism inducing the comparison permutation transports one
affine point to the other. -/
theorem comp_eq_of_frameComparison (hm : P.Monic) (hs : P.Separable)
    (hL : (P.map (algebraMap k L)).Splits) (hΩ : (P.map (algebraMap k Ω)).Splits)
    (j : L →ₐ[k] Ω) (f : Chart P P.natDegree →ₐ[k] L) (g : Chart P P.natDegree →ₐ[k] Ω)
    (σ : L ≃ₐ[k] L) (hσ : MulAction.toPermHom (L ≃ₐ[k] L) (P.rootSet L) σ =
      frameComparison hm hs hL hΩ j f g) : (j.comp σ.toAlgHom).comp f = g := by
  let u := pointsEquivFrames hm hs.map hL f
  let v := pointsEquivFrames hm hs.map hΩ g
  let b := rootsAlong hL j
  apply point_ext
  intro i
  have h := Equiv.congr_fun hσ (u i)
  change _ = b.symm (v (u.symm (u i))) at h
  rw [u.symm_apply_apply] at h
  have z := congrArg Subtype.val (b.eq_symm_apply.mp h)
  exact z

/-- A monic separable polynomial with full root-permutation monodromy over a
splitting extension has a field as its ordered-root coordinate algebra. -/
theorem chart_isField_of_full_action [Algebra.IsAlgebraic k L] (hm : P.Monic) (hs : P.Separable)
    (hL : (P.map (algebraMap k L)).Splits)
    (hfull : Function.Surjective (MulAction.toPermHom (L ≃ₐ[k] L) (P.rootSet L))) :
    IsField (Chart P P.natDegree) := by
  have : Algebra.Etale k (Chart P P.natDegree) := chart_etale hm hs _
  let Ω := AlgebraicClosure k
  let j : L →ₐ[k] Ω := IsAlgClosed.lift
  let u := (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hs hL)).symm
  let f := (pointsEquivFrames hm hs.map hL).symm u
  apply etale_isField_of_factors (Ω := Ω) f
  intro g
  have hΩ : (P.map (algebraMap k Ω)).Splits := IsAlgClosed.splits _
  obtain ⟨σ, hσ⟩ := hfull (frameComparison hm hs hL hΩ j f g)
  exact ⟨j.comp σ.toAlgHom, (comp_eq_of_frameComparison hm hs hL hΩ j f g σ hσ).symm⟩

/-- For the canonical splitting field, full symmetric monodromy makes the
entire generic ordered-root algebra a field. -/
theorem chart_isField_of_full_splitting_action (hm : P.Monic) (hs : P.Separable)
    (hfull : Function.Surjective (MulAction.toPermHom P.Gal (P.rootSet P.SplittingField))) :
    IsField (Chart P P.natDegree) :=
  chart_isField_of_full_action hm hs (IsSplittingField.splits P.SplittingField P) hfull

end HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootAlgebra
