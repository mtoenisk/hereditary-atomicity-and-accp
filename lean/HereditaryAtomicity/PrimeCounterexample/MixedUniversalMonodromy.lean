import HereditaryAtomicity.PrimeCounterexample.MixedGenericTaggedAction
import HereditaryAtomicity.PrimeCounterexample.MixedJointSymmetric
import HereditaryAtomicity.PrimeCounterexample.MixedUniversalTaggedTransposition

/-! # Full product monodromy of the universal tagged family -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedUniversalMonodromy

open Polynomial MixedGenericTaggedAction MixedJointSymmetric MixedTangentLineMap
open scoped Polynomial

universe u

variable {k : Type u} {I J : Type*} [Field k] [Infinite k] [IsAlgClosed k]
  [Fintype I] [Fintype J]

/-- Over the four independent coefficients of the cubic, every tuple of
permutations of the tagged root sets occurs under a single automorphism
of their common splitting field. -/
theorem surjective_genericTagged (e w : I → k) (h : I → J → k) (htags : Function.Injective h)
    (slot : J → ℕ) (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    Function.Surjective (jointAction fun i => genericTagged (e i) (w i) (h i) slot m n) := by
  let A := MvPolynomial (Fin 4) k
  let E := FractionRing A
  let F (i : I) := genericTagged (e i) (w i) (h i) slot m n
  let L := JointField F
  apply surjective_jointAction F
  · intro i
    exact ((universalTagged_monicOfDegree (m := m) (e i) (w i) (h i) slot hn
      (fun j => (hs j).2)).monic.map (algebraMap A E)).ne_zero
  · intro i
    exact isMultiplyPretransitive_genericTagged (e i) (w i) (h i) slot hm hn (fun j => (hs j).2)
  · intro i
    exact universalTagged_isolated_transposition (E := E) (L := L) e w h htags slot hslot hm hn hs i

end HereditaryAtomicity.PrimeCounterexample.MixedUniversalMonodromy
