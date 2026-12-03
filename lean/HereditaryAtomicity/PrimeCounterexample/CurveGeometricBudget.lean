import HereditaryAtomicity.PrimeCounterexample.CurveGeometricRun
import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget
import HereditaryAtomicity.PrimeCounterexample.CurveUnionRatio

/-! # The numerical budget and strict chain for the protected geometric run -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

variable {p : ℕ} [Fact p.Prime]

/-- Exact normalized ratio size in the common union, read from the two
integer coordinate poles on the upper stage. -/
theorem OrdinaryRound.ratio_size (T : Run (fun s : GeometricStage p => s.1)) (i : ℕ)
    (O : OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) :
    T.poleLength.degree (T.ratio i) = T.poleLength.degree (T.endpoint i) * O.equation.m /
      ((O.equation.m+O.equation.n : ℕ) : ℝ) := by
  apply T.ratio_size_of_pole_balance i O.equation.m O.equation.n O.equation.prime.pos
    (T.stage (i+1)).2.infinity
  change (O.equation.m : ℤ) * (T.stage (i+1)).2.pole (T.stage (i+1)).1.endpoint =
    (O.equation.n : ℤ) * (T.stage (i+1)).2.pole (T.stage (i+1)).1.ratio
  rw [O.endpointPole, O.ratioPole]
  ring

/-- The size of every endpoint stays above seven and at most eight. Each
ordinary ratio has positive size less than its own dyadic allowance. -/
theorem Run.geometric_budget (T : Run (fun s : GeometricStage p => s.1))
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) (i : ℕ) :
    7 < T.poleLength.degree (T.endpoint i) ∧ T.poleLength.degree (T.endpoint i) ≤ 8 ∧
      0 < T.poleLength.degree (T.ratio i) ∧ T.poleLength.degree (T.ratio i) < 1 / (2 : ℝ)^(i+1) := by
  let e (j : ℕ) := T.poleLength.degree (T.endpoint j)
  have hn (j : ℕ) : T.endpoint j ≠ 0 := by
    intro hz
    apply (T.stage j).1.primitive 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val hz).symm
  have he : e 0 = 8 := by
    apply (T.poleLength_inclusion 0 (T.stage 0).1.endpoint).trans
    rw [hseed]
    exact (seedStage p).poleLength_coordinate
  have hstep j : e (j+1) = e j - e j * (O j).equation.m /
      (((O j).equation.m+(O j).equation.n : ℕ) : ℝ) := by
    have hy := right_ne_zero_of_mul ((T.endpoint_eq_mul_ratio j).symm.trans_ne (hn j))
    have hsum := T.poleLength.map_mul (T.endpoint (j+1)) (T.ratio j) (hn _) hy
    rw [← T.endpoint_eq_mul_ratio, (O j).ratio_size T j] at hsum
    dsimp [e]
    linarith only [hsum]
  rw [(O i).ratio_size T i]
  exact CurveEquation.endpoint_budget_of_choices (fun j => (O j).equation) e he hstep i

/-- Consequently the specified endpoint ideals give a strict ascending
chain in the actual direct limit. -/
theorem Run.geometric_strict_chain (T : Run (fun s : GeometricStage p => s.1))
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) :
    StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain :=
  T.strict_endpoint_chain T.poleLength (fun i => (T.geometric_budget hseed O i).2.2.1)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
