import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.OrdinaryProtected
import HereditaryAtomicity.PrimeCounterexample.CurveSeed

/-!
# The finite protected list at a fixed-field ordinary step

The prescribed list contains all closed points of bounded seed degree and
all the zero and critical points of the old endpoint.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation

variable (p : ℕ) [Fact p.Prime]
variable (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra (ZMod p) A]
  [Algebra (CurveSeed.Ring p) A] [Module.Finite (CurveSeed.Ring p) A]
  [Algebra.FormallySmooth (ZMod p) A]

/-- The index type is the finite list itself, with no repetitions. -/
theorem exists_protected_list (e : A) (he : e ≠ 0)
    (hde : KaehlerDifferential.D (ZMod p) A e ≠ 0) (round : ℕ) :
    ∃ T : Finset (Ideal A), (∀ q ∈ T, q.IsMaximal) ∧
      (∀ q : Ideal A, q.IsMaximal → e ∈ q ∨ CriticalAtIdeal (ZMod p) q e → q ∈ T) ∧
      (∀ q ∈ CurveSeed.pointsOverDegreeLE p A round, q ∈ T) := by
  classical
  let S := {q : Ideal A | q.IsMaximal ∧ (e ∈ q ∨ CriticalAtIdeal (ZMod p) q e)}
  let B := CurveSeed.pointsOverDegreeLE p A round
  have hs : S.Finite := finite_protected_maximals e he hde
  have hb : B.Finite := CurveSeed.finite_pointsOverDegreeLE p A round
  refine ⟨(hs.union hb).toFinset, ?_, ?_, ?_⟩
  · intro q hq
    rcases (hs.union hb).mem_toFinset.mp hq with h | ⟨P,hP,_,hpr,hover⟩
    · exact h.1
    · let := hP
      let := hpr
      let := hover
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := CurveSeed.Ring p) q
        (hover.over ▸ hP)
  · intro q hq h
    exact (hs.union hb).mem_toFinset.mpr (Or.inl ⟨hq,h⟩)
  · intro q hq
    exact (hs.union hb).mem_toFinset.mpr (Or.inr hq)

/-- The quotient by a nonzero endpoint of a Dedekind stage is Artinian. -/
theorem artinian_endpoint_quotient (B : Type*) [CommRing B] [IsDedekindDomain B]
    {e : B} (he : e ≠ 0) : IsArtinianRing (B ⧸ Ideal.span {e}) := by
  classical
  apply isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
  refine ⟨inferInstance, Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr ?_⟩
  intro q hq
  apply hq.1.1.isMaximal
  intro hbot
  exact he ((hbot ▸ hq.1.2 (Ideal.subset_span (Set.mem_singleton e))) : e ∈ (⊥ : Ideal B))

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
