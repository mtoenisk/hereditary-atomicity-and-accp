import HereditaryAtomicity.PrimeCounterexample.CurveCutoffBlocks
import HereditaryAtomicity.PrimeCounterexample.CurvePoleQuantum

/-! # The fixed-field small-divisor block criterion

The rational infinity at the cutoff supplies the full prime-field constants.
The normalized norm degree supplies the cutoff lattice. Every subsequent
bound is evaluated in the stage in which its equation was constructed.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

open CharTwoCounterexample StageUnion
open scoped RatFunc Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {σ : Type*} {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p}
variable (T : Run view)

local instance finiteStageField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

private theorem poleLength_prepared (i : ℕ) (b : (view (T.prepared i)).ring) :
    T.poleLength.degree (Subalgebra.inclusion (T.prepared_le i) b) =
      (view (T.prepared i)).poleLength.degree b := by
  let d : T.rings (i+1) := Subalgebra.inclusion (T.ordinary i).le b
  exact (T.poleLength_inclusion (i+1) d).trans
    (Stage.poleLength_inclusion _ _ (T.ordinary i).le b)

/-- A rational cutoff infinity, the subsequent balanced size gaps and the
ordinary one-step divisor theorems suffice for the `HasSmallBlockDivisors`
hypothesis of Frobenius return, with the actual ratios of this run. -/
theorem hasSmallBlockDivisors_of_curve_poles [Algebra (ZMod p) T.domain]
    (c N : ℕ) (f : T.rings c) (hf : f ≠ 0)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage c)).ring))
    (hgap : ∀ i ≥ c, ∀ b : (view (T.prepared i)).ring, (b : CommonField p) ∉ T.rings i →
      1 ≤ (view (T.prepared i)).poleLength.degree b)
    (hd : ∀ i (hi : c ≤ i) (g : T.rings (i+1)),
      g ∣ Subalgebra.inclusion (T.rings.monotone (hi.trans (Nat.le_succ i))) f →
      (view (T.stage (i+1))).poleLength.degree g < 1 →
        ∃ (b : (view (T.prepared i)).ring) (a : ℕ),
          b ∣ Subalgebra.inclusion ((T.rings.monotone hi).trans (T.before i).le) f ∧
          a ≤ N ∧ (g : CommonField p) = b * ((view (T.stage (i+1))).ratio : CommonField p)^a) :
    HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio (inclusion T.rings c f) := by
  classical
  let δ : ℝ := 8 / (Module.finrank (RatFunc (ZMod p)) (FractionRing (view (T.stage c)).ring) : ℝ)
  have hfin := (view (T.stage c)).absolute_degree_pos
  have hδ : 0 < δ := div_pos (by norm_num) (Nat.cast_pos.mpr hfin)
  let sz (x : CommonField p) : ℝ := if h : x ∈ T.domain then T.poleLength.degree ⟨x, h⟩ else 0
  have hsz (x : T.domain) : T.poleLength.degree x = sz x := by simp [sz, x.property]
  apply T.hasSmallBlockDivisors_of_prepared_descent T.poleLength sz hsz c N f hf hδ
  · intro b hb
    obtain ⟨n, hn⟩ := (view (T.stage c)).poleLength_discrete b hb
    refine ⟨(n : ℤ), ?_⟩
    rw [T.poleLength_inclusion]
    simpa only [Int.cast_natCast] using hn
  · intro b _ h
    rw [T.poleLength_inclusion] at h
    obtain ⟨α, hα⟩ := ((view (T.stage c)).poleLength_zero_iff P b).mp h
    have heq : (algebraMap (CurveSeed.Ring p) T.domain).comp Polynomial.C =
        algebraMap (ZMod p) T.domain := Subsingleton.elim _ _
    exact ⟨α, (congrArg (inclusion T.rings c) hα).trans
      (((inclusion T.rings c).commutes _).trans (RingHom.congr_fun heq α))⟩
  · intro i hi b hb
    calc
      1 ≤ (view (T.prepared i)).poleLength.degree b := hgap i hi b hb
      _ = _ := (T.poleLength_prepared i b).symm.trans (hsz _)
  · intro i hi g hg hs
    apply hd i hi g hg
    calc
      _ = _ := (T.poleLength_inclusion (i+1) g).symm.trans (hsz _)
      _ < 1 := hs

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run
