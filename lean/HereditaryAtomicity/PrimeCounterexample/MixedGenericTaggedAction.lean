import HereditaryAtomicity.PrimeCounterexample.MixedGenericCoordinates
import HereditaryAtomicity.PrimeCounterexample.MixedGenericRootAction
import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap

/-!
# Double transitivity over the universal cubic coefficient field

The coefficients on the affine four-space are independent in the marked-root
model. The root-pair action therefore descends to the function field of the
universal parameter space.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedGenericTaggedAction

open Polynomial MixedSpecialization MixedRationalParameters MixedTangentLineMap
open MixedGenericCoordinates MixedGenericRootAction
open scoped Polynomial

attribute [local instance] Polynomial.algebra

variable {k J : Type*} [Field k] [Fintype J]

/-- The literal universal section, now over the function field of cubic coefficients. -/
abbrev genericTagged (e w : k) (h : J → k) (slot : J → ℕ) (m n : ℕ) :
    (FractionRing (MvPolynomial (Fin 4) k))[X] :=
  (universalTagged e w h slot m n).map
    (algebraMap (MvPolynomial (Fin 4) k) (FractionRing (MvPolynomial (Fin 4) k)))

/-- Embedding the four-coordinate function field identifies the generic polynomial
with the cubic used in the ordered-pair action, including its original labels. -/
theorem genericTagged_map (e w : k) (h : J → k) (slot : J → ℕ) (m n : ℕ) :
    let u := algebraMap k (HighField k)
    (genericTagged e w h slot m n).map (fractionCoordinates k) =
      ((taggedGraph (u e) (u w) (u ∘ h) slot m n).map (mapRingHom (highMap k))).eval
        (genericCubic (first k) (second k)) := by
  dsimp only
  have hcomp : (fractionCoordinates k).comp
      (algebraMap (MvPolynomial (Fin 4) k) (FractionRing (MvPolynomial (Fin 4) k))) =
      coordinates k := RingHom.ext (fractionCoordinates_algebraMap k)
  have hC : (coordinates k).comp MvPolynomial.C = (highMap k).comp (algebraMap k (HighField k)) :=
    RingHom.ext (coordinates_C k)
  rw [genericTagged, Polynomial.map_map, hcomp, universalTagged_map, hC, coordinates_X_zero,
    coordinates_X_one, coordinates_X_two, coordinates_X_three, ← map_taggedGraph,
    Polynomial.map_map, mapRingHom_comp]
  rfl

/-- For both endpoint charts the Galois group of the true four-coefficient generic
section acts doubly transitively on the roots in its splitting field. -/
theorem isMultiplyPretransitive_genericTagged (e w : k) (h : J → k) (slot : J → ℕ)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, slot j < n) :
    let P := genericTagged e w h slot m n
    MulAction.IsMultiplyPretransitive P.Gal (P.rootSet P.SplittingField) 2 :=
  tagged_isMultiplyPretransitive_of_map_generic _ _ _ slot hm hn hs (first k) (second k)
    (fractionCoordinates k) _ (genericTagged_map e w h slot m n)

end HereditaryAtomicity.PrimeCounterexample.MixedGenericTaggedAction
