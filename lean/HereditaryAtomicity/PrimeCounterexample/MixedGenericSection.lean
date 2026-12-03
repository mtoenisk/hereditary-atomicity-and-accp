import HereditaryAtomicity.PrimeCounterexample.MixedAnchoredSection
import HereditaryAtomicity.PrimeCounterexample.MixedOrbitSeparation

/-! # The free constant and linear coefficients of a tagged graph section -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedGenericRootAction

open Polynomial IntermediateField
open scoped Polynomial algebraAdjoinAdjoin

noncomputable section

variable {K : Type*} [Field K]

/-- If the root coordinate is transcendental, solving its equation gives a
transcendental constant parameter whenever the numerator dominates the denominator. -/
theorem exists_constant_parameter {L : Type*} [Field L] [Algebra K L] (U V : K[X])
    (hV : V ≠ 0) (hd : V.natDegree < U.natDegree) (t : L) (ht : Transcendental K t) :
    ∃ φ : RatFunc K →+* L, φ.comp (algebraMap K (RatFunc K)) = algebraMap K L ∧
      φ RatFunc.X = -aeval t U / aeval t V := by
  let v := -aeval t U / aeval t V
  have hzero : aeval t V ≠ 0 := fun h => ht ⟨V,hV,h⟩
  let E := K⟮v⟯
  let c : E := AdjoinSimple.gen K v
  let P := U.map (algebraMap K E) + C c * V.map (algebraMap K E)
  have hdeg : P.natDegree = U.natDegree := by
    dsimp only [P]
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_map]
    exact (natDegree_C_mul_le _ _).trans_lt (by simpa only [natDegree_map] using hd)
  have htr : Transcendental K v := by
    intro halg
    let : Algebra.IsAlgebraic K E := isAlgebraic_adjoin_simple halg.isIntegral
    apply (Algebra.IsAlgebraic.transcendental_iff K E).mp ht
    refine ⟨P,fun he => ?_, ?_⟩
    · rw [he, natDegree_zero] at hdeg
      omega
    · simp only [P, map_add, map_mul, aeval_map_algebraMap, aeval_C]
      change aeval t U + v * aeval t V = 0
      simp [v,hzero]
  let e := RatFunc.algEquivOfTranscendental v htr
  refine ⟨E.val.toRingHom.comp e.toRingHom, RingHom.ext fun a => ?_, ?_⟩
  · exact congrArg E.val (e.commutes a)
  · exact RatFunc.algEquivOfTranscendental_X v htr


open MixedSpecialization OrdinaryPresentation

open Classical in
/-- Base-changing the tagged graph and retaining two free coefficients writes
the specialized graph as an affine-linear pencil over either endpoint chart. -/
theorem taggedGraph_eval_affine {L : Type*} [Field L] (φ : K →+* L)
    {ι : Type*} [Fintype ι] (e w : K) (h : ι → K) (slot : ι → ℕ) (m n : ℕ)
    (c₂ c₃ : K) (c₀ c₁ : L) :
    ((taggedGraph e w h slot m n).map (mapRingHom φ)).eval
        (MixedOrdinary.cubic c₀ c₁ (φ c₂) (φ c₃)) =
      (taggedFibre e w h slot 0 0 c₂ c₃ m n).map φ +
        (C c₀ + C c₁ * X) * (if e = 0 then 1 else X^m : K[X]).map φ := by
  classical
  by_cases he : e = 0 <;>
    simp [taggedGraph,graph,taggedFibre,endpointZeroPolynomial,ratioEliminant,he,
      MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_sum,eval_finsetSum] <;> ring

end
end HereditaryAtomicity.PrimeCounterexample.MixedGenericRootAction
