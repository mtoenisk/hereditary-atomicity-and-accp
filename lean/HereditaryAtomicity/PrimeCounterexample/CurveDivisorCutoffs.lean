import HereditaryAtomicity.PrimeCounterexample.CurvePoleQuantum
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-! # The late ordinary cutoff at the actual upper infinity

The normalized degree of every old function is unchanged in the new stage.
All upper integer logs differ from normalized sizes by one positive
factor. This converts the growing degree and endpoint size estimates into
the strict pole inequalities used by ordinary divisor descent.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample DivisorCutoff
open scoped RatFunc Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
local instance cutoffStageField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

set_option maxHeartbeats 800000 in
/-- The criterion is expressed in the old normalized size, so the same
cutoff for a fixed dividend works at all sufficiently late ordinary steps. -/
theorem CurveEquation.ordinary_divisor_cutoffs
    (S T : Stage (CurveSeed.Ring p) (CommonField p) p)
    {v : Valuation (FractionRing S.ring) ℤᵐ⁰} {ι : Type*} [Fintype ι]
    {I : ι ↪ Ideal S.ring} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {j : ℕ}
    (Q : CurveEquation p S.endpoint v I U j)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing T.ring)) (hST : S.ring ≤ T.ring)
    (f : S.ring) (hf : f ≠ 0) (g : T.ring) (hg : g ≠ 0) (hsmall : T.poleLength.degree g < 1)
    (hbefore : 1 ≤ S.poleLength.degree S.endpoint) (hafter : 1 ≤ T.poleLength.degree T.endpoint)
    {first N : ℕ} (hi : ordinaryDivisorCutoff first N (S.poleLength.degree f) < j) :
    let u := (P.point.valuation (FractionRing T.ring)).comap (algebraMap T.ring (FractionRing T.ring))
    first < j ∧ 2 * Q.m * N ≤ Q.m + Q.n ∧
      (u g).log < (u T.endpoint).log ∧
      2 * ((u (Subalgebra.inclusion hST f)).log : ℝ) <
        Q.m * ((u (Subalgebra.inclusion hST S.endpoint)).log : ℝ) := by
  intro u
  have hn (V : Stage (CurveSeed.Ring p) (CommonField p) p) : V.endpoint ≠ 0 := fun h =>
    V.primitive 0 (by simp [h, zero_pow (Fact.out : p.Prime).ne_zero])
  have hinj := Subalgebra.inclusion_injective hST
  have hf' := (map_ne_zero_iff _ hinj).mpr hf
  have he' := (map_ne_zero_iff _ hinj).mpr (hn S)
  let C : ℝ := (Module.finrank (RatFunc (ZMod p)) (FractionRing T.ring) : ℝ) / 8
  have hc : 0 < C := div_pos (Nat.cast_pos.mpr T.absolute_degree_pos) (by norm_num)
  have hl (x : T.ring) (hx : x ≠ 0) : ((u x).log : ℝ) = T.poleLength.degree x * C :=
    T.log_eq_scale_poleLength P x hx
  obtain ⟨hfirst, hM, hlate⟩ := ordinaryDivisorCutoff_spec hi Q.late Q.loss hbefore
  refine ⟨hfirst, hM, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_right (hsmall.trans_le hafter) hc
    rw [← hl g hg, ← hl _ (hn T)] at h
    exact (Int.cast_lt (R := ℝ)).mp h
  · rw [hl _ hf', hl _ he', Stage.poleLength_inclusion S T hST f,
      Stage.poleLength_inclusion S T hST S.endpoint, ← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hlate hc

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
