import HereditaryAtomicity.CharP.FunctionFieldPlace

/-!
# A pole of a transcendental function

A transcendental element lies outside the integral closure of the constants.
Valuative separation supplies an actual valuation subring containing the
constants and excluding that element. In a finitely generated function field
of transcendence degree one, the valuation is a genuine discrete place.
This supplies the pole used to choose a sole-pole separating coordinate,
without first constructing a zero place or a full divisor.
-/

namespace HereditaryAtomicity.CharP.FunctionField

/-- A transcendental element has a pole at an actual valuation subring containing
all constants. No finite-generation or discreteness hypothesis is needed. -/
theorem exists_valuationSubring_pole_of_transcendental
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    {t : L} (ht : Transcendental k t) :
    ∃ V : ValuationSubring L, V ≠ ⊤ ∧
      (∀ c : k, algebraMap k L c ∈ V) ∧ t ∉ V := by
  have htI : t ∉ (integralClosure k L).toSubring := by
    intro h
    exact ht ((show IsIntegral k t from h).isAlgebraic)
  obtain ⟨V, hIV, htV⟩ :=
    (integralClosure k L).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn htI
  refine ⟨V, ?_, ?_, htV⟩
  · intro hV
    exact htV (by simp [hV])
  · intro c
    exact hIV ((integralClosure k L).algebraMap_mem c)

/-- Every transcendental element of a one-variable function field has a pole at
an intrinsic place. The constants need only be perfect, not finite or full. -/
theorem exists_place_pole_of_transcendental
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    [PerfectField k] [Algebra.EssFiniteType k L]
    (htr : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) :
    ∃ P : _root_.FunctionField.Place k L, 1 < P.valuation t := by
  obtain ⟨V, hV, hk, htV⟩ := exists_valuationSubring_pole_of_transcendental k L ht
  let P := placeOfValuationSubringOfTrdegOne k L htr V hV hk
  refine ⟨P, lt_of_not_ge ?_⟩
  intro hle
  apply htV
  rw [← Valuation.mem_valuationSubring_iff, P.valuationSubring_valuation] at hle
  exact hle

/-- A nonzero function with a zero at one place has a pole at some place. -/
theorem exists_place_pole_of_zero
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    [PerfectField k] [Algebra.EssFiniteType k L]
    (htr : Algebra.trdeg k L = 1) {t : L} (ht : t ≠ 0)
    (P : _root_.FunctionField.Place k L) (hzero : P.valuation t < 1) :
    ∃ Q : _root_.FunctionField.Place k L, 1 < Q.valuation t := by
  apply exists_place_pole_of_transcendental k L htr
  exact Valuation.transcendental_of_ne_one k t ht (ne_of_lt hzero)

end HereditaryAtomicity.CharP.FunctionField
