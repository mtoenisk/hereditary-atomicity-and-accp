import HereditaryAtomicity.PrimeCounterexample.IdealEndpointComponentImage
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticImage

/-! # The selected ordinary chart over a literal intermediate field

The arithmetic and geometric coefficient rings are the actual subrings of
the common field. The same realization identifies a selected stage with its
chart over the intermediate coefficient ring as an algebra over that ring.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage
open scoped TensorProduct

variable {U : Type*} [Field U] (l : Type*) [Field l] [Algebra l U]

/-- The coefficient subring is the underlying ring of the affine algebra
generated over the enlarged constant field. -/
theorem stage_toSubring_eq_coefficientRing (A : Subring U) :
    (Stage l A).toSubring = coefficientRing A (algebraMap l U) := by
  change (Algebra.adjoin l (A : Set U)).toSubring = _
  rw [Algebra.adjoin_eq_ring_closure]
  exact congrArg Subring.closure (Set.union_comm _ _)

/-- In particular the prescribed generated component is the actual chart over
the intermediate affine algebra, with its natural algebra structure. -/
theorem literal_extension_eq_componentRing (A : Subring U) (J : Ideal A) (y : U) :
    (extension (J.map (oldMap l A)) y).toSubring =
      componentRing A (algebraMap l U) J y := by
  exact extension_eq_componentRing A (algebraMap l U) J y (Stage l A).toSubring
    (stage_toSubring_eq_coefficientRing l A) (fun _ ha => Algebra.subset_adjoin ha)

/-- The selected component is identified as an algebra over its entire old
arithmetic coefficient ring. The equivalence fixes ambient field elements. -/
def selectedLiteralChartEquiv (A B : Subring U) [Algebra (Stage l A) B]
    [IsScalarTower (Stage l A) B U] (J : Ideal A) (y : B)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) :
    B ≃ₐ[Stage l A] extension (J.map (oldMap l A)) (y : U) := by
  let e := RingEquiv.subringCongr (hB.trans (literal_extension_eq_componentRing l A J (y : U)).symm)
  refine AlgEquiv.ofRingEquiv (f := e) fun a => ?_
  apply Subtype.ext
  exact (IsScalarTower.algebraMap_apply (Stage l A) B U a).symm

@[simp] theorem selectedLiteralChartEquiv_coe (A B : Subring U) [Algebra (Stage l A) B]
    [IsScalarTower (Stage l A) B U] (J : Ideal A) (y : B)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) (b : B) :
    (selectedLiteralChartEquiv l A B J y hB b : U) = b := rfl

/-- The evolving ideal on the embedded ring is exactly the divided ideal
of its chart. Cancellation uses only that its distinguished ratio is nonzero. -/
theorem selectedLiteralChartEquiv_nextIdeal (A B : Subring U) [Algebra (Stage l A) B]
    [IsScalarTower (Stage l A) B U] (J : Ideal A) (y : B) (hy : (y : U) ≠ 0)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) (i : A ≤ B) (K : Ideal B)
    (hK : J.map (Subring.inclusion i) = Ideal.span {y} * K) :
    K.map (selectedLiteralChartEquiv l A B J y hB).toRingHom = nextIdeal (J.map (oldMap l A)) (y : U) := by
  let e := selectedLiteralChartEquiv l A B J y hB
  let D := extension (J.map (oldMap l A)) (y : U)
  let z := ratio (J.map (oldMap l A)) (y : U)
  have hfg : e.toRingHom.comp (Subring.inclusion i) = (algebraMap (Stage l A) D).comp (oldMap l A) := rfl
  have he : e.toRingHom y = z := rfl
  have hz : z ≠ 0 := fun h => hy (congrArg Subtype.val h)
  apply (Ideal.span_singleton_mul_right_inj hz).mp
  have h := congrArg (Ideal.map e.toRingHom) hK
  rw [Ideal.map_map, hfg, ← Ideal.map_map, Ideal.map_mul, Ideal.map_span, Set.image_singleton, he] at h
  exact h.symm.trans (ratio_mul_nextIdeal (J.map (oldMap l A)) (y : U) hy).symm

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
