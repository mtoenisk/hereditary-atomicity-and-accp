import HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
import HereditaryAtomicity.PrimeCounterexample.MixedUniversalMonodromy

/-! # Full arithmetic monodromy over the three slope coefficients and the vertical variable -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters

open Polynomial MixedJointSymmetric MixedTangentLineMap MixedGenericTaggedAction
open scoped Polynomial

universe u

variable {k E : Type u} [Field k] [Infinite k] [IsAlgClosed k] [Field E]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The full joint action is independent of the model used for the function
field of the universal coefficient ring. -/
theorem surjective_universal_fraction_model [Algebra (MvPolynomial (Fin 4) k) E]
    [IsFractionRing (MvPolynomial (Fin 4) k) E] (e w : I → k) (h : I → J → k)
    (htags : Function.Injective h) (slot : J → ℕ) (hslot : Function.Injective slot)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    Function.Surjective (jointAction (fun i => (universalTagged (e i) (w i) (h i) slot m n).map
      (algebraMap (MvPolynomial (Fin 4) k) E))) := by
  let A := MvPolynomial (Fin 4) k
  let F (i : I) := (universalTagged (e i) (w i) (h i) slot m n).map (algebraMap A E)
  let L := JointField F
  apply surjective_jointAction F
  · intro i
    exact ((universalTagged_monicOfDegree (m := m) (e i) (w i) (h i) slot hn
      (fun j => (hs j).2)).monic.map (algebraMap A E)).ne_zero
  · intro i
    let v := IsLocalization.algEquiv (nonZeroDivisors A) E (UniversalField k)
    let φ := MixedGenericCoordinates.fractionCoordinates k
    let θ := φ.comp v.toRingHom
    have hc : θ.comp (algebraMap A E) = φ.comp (algebraMap A (UniversalField k)) :=
      RingHom.ext fun a => congrArg φ (v.commutes a)
    apply MixedGenericRootAction.tagged_isMultiplyPretransitive_of_map_generic _ _ _ slot hm hn
      (fun j => (hs j).2) (MixedRationalParameters.first k) (MixedRationalParameters.second k) θ
    refine Eq.trans ?_ (genericTagged_map (e i) (w i) (h i) slot m n)
    change ((universalTagged (e i) (w i) (h i) slot m n).map (algebraMap A E)).map θ =
      ((universalTagged (e i) (w i) (h i) slot m n).map (algebraMap A (UniversalField k))).map φ
    rw [Polynomial.map_map, hc, Polynomial.map_map]
  · intro i
    exact universalTagged_isolated_transposition (E := E) (L := L) e w h htags slot hslot hm hn hs i

/-- The literal tagged graph specialized at the common vertical cubic over k(b₁,b₂,b₃)(T). -/
def verticalTagged (e w : k) (h : J → k) (slot : J → ℕ) (m n : ℕ) : (LineField k)[X] :=
  ((MixedSpecialization.taggedGraph e w h slot m n).map (mapRingHom (constants k))).eval
    (MixedOrdinary.cubic RatFunc.X (RatFunc.C (direction k 0)) (RatFunc.C (direction k 1))
      (RatFunc.C (direction k 2)))

/-- On the common vertical pencil, before extension of the three direction constants,
all permutations of every labelled root set occur simultaneously. -/
theorem surjective_verticalTagged (e w : I → k) (h : I → J → k) (htags : Function.Injective h)
    (slot : J → ℕ) (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    Function.Surjective (jointAction fun i => verticalTagged (e i) (w i) (h i) slot m n) := by
  let A := MvPolynomial (Fin 4) k
  let V := LineField k
  let φ := (fieldEquiv k).toRingHom.comp (algebraMap A (UniversalField k))
  let : Algebra A V := φ.toAlgebra
  let : IsFractionRing A V := IsFractionRing.of_algEquiv
    (AlgEquiv.ofRingEquiv (R := A) (f := fieldEquiv k) (fun _ => rfl))
  have hF : (fun i => (universalTagged (e i) (w i) (h i) slot m n).map (algebraMap A V)) =
      (fun i => verticalTagged (e i) (w i) (h i) slot m n) := by
    funext i
    change (universalTagged (e i) (w i) (h i) slot m n).map φ = _
    rw [← Polynomial.map_map]
    exact MixedVerticalParameters.universalTagged_map k _ _ _ _ _ _
  exact Eq.mp (congrArg (fun f : I → V[X] => Function.Surjective (jointAction f)) hF)
    (surjective_universal_fraction_model e w h htags slot hslot hm hn hs)

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalParameters
