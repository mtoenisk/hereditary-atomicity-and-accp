import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion
import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget
import HereditaryAtomicity.PrimeCounterexample.MixedFutureOrders

/-! # Endpoint and degree bounds for the realized adaptive mixed tower -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedRoundPreparation
variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U} {s : ℕ} {u : Fin s → S}
variable {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

/-- The tag degrees grow strictly even across a post-ordinary refinement. -/
theorem ordinary_m_increases (i : ℕ) : (V.round i).prep.weights.m < (V.round (i+1)).prep.weights.m := by
  let W := (V.round (i+1)).prep.weights
  have hm : (V.round i).prep.weights.m ≤ priorPeak (V.state (i+1)) := by
    have h := Finset.le_sup (f := (V.state (i+1)).m) (Finset.mem_univ (Fin.last i))
    change _ ≤ Finset.univ.sup (V.state (i+1)).m
    apply le_trans _ h
    rw [V.next_eq i]
    simp [Refinement.enlarge, Selected.next]
  apply lt_of_le_of_lt _ W.decreases
  exact hm.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) W.positive))

/-- The cumulative loss never exhausts the dyadic endpoint allowance.
The only numerical input about each finite extension is its Newton pole ratio. -/
theorem endpoint_budget (L : NonnegativeAdditiveLength V.unionRing) (hseed : L.degree (V.e 0) = 8)
    (hsize : ∀ i, (((V.round i).prep.weights.m + (V.round i).prep.weights.n : ℕ) : ℝ) * L.degree (V.y i) =
      (V.round i).prep.weights.m * L.degree (V.e i)) (i : ℕ) :
    (7 + 1 / (2 : ℝ)^i ≤ L.degree (V.e i) ∧ L.degree (V.e i) ≤ 8) ∧
      0 < L.degree (V.y i) ∧ L.degree (V.y i) < 1 / (2 : ℝ)^(i+1) := by
  let m (j : ℕ) := (V.round j).prep.weights.m
  let M (j : ℕ) := m j + (V.round j).prep.weights.n
  have hm (j : ℕ) : 0 < m j := Nat.zero_lt_of_lt (V.round j).prep.weights.m_large
  have loss (j : ℕ) : 2^(j+4)*m j < M j := (V.round j).prep.weights.loss
  have ratio (j : ℕ) : L.degree (V.y j) = L.degree (V.e j) * m j / M j := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (loss j)).ne')).mpr
    simpa [m,M,mul_comm] using hsize j
  have hstep (j : ℕ) : L.degree (V.e (j+1)) = L.degree (V.e j) - L.degree (V.e j) * m j / M j := by
    have hx : V.e (j+1) ≠ 0 := fun h => (V.state (j+1)).nonzero (congrArg Subtype.val h)
    have hy : V.y j ≠ 0 := fun h => (V.round j).chosen.y_ne (congrArg Subtype.val h)
    have h := congrArg L.degree (V.split j)
    rw [L.map_mul _ _ hx hy, ratio j] at h
    linarith
  have bound := CurveSchedule.endpoint_budget m M (fun j => L.degree (V.e j)) hseed hm loss hstep i
  rwa [← ratio i] at bound

/-- A single index works for all future ordinary rounds of this same run. -/
theorem ordinary_numerical_cutoff (L : NonnegativeAdditiveLength V.unionRing) (start R : ℕ) (top : ℝ)
    (hseed : L.degree (V.e 0) = 8)
    (hsize : ∀ i, (((V.round i).prep.weights.m + (V.round i).prep.weights.n : ℕ) : ℝ) * L.degree (V.y i) =
      (V.round i).prep.weights.m * L.degree (V.e i)) :
    ∃ C ≥ start, ∀ i ≥ C, 2*(V.round i).prep.weights.m*R ≤ (V.round i).prep.weights.m + (V.round i).prep.weights.n ∧
      2*top < (V.round i).prep.weights.m * L.degree (V.e i) := by
  obtain ⟨C,hC,h⟩ := MixedDivisorMarking.numerical_cutoff start 0 R top
  refine ⟨C,by simpa using hC,fun i hi => ?_⟩
  let W := (V.round i).prep.weights
  have hm (j : ℕ) : j ≤ (V.round j).prep.weights.m := by
    induction j with
    | zero => omega
    | succ j ih => exact ih.trans_lt (V.ordinary_m_increases j)
  have hpow : 2^(i+3) ≤ 2^(i+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmass := (V.endpoint_budget L hseed hsize i).1.1
  have he : 1 ≤ L.degree (V.e i) := by linarith [show (0:ℝ) ≤ 1/(2:ℝ)^i by positivity]
  exact (h i W.m (W.m+W.n) _ hi (hm i) ((Nat.mul_le_mul_right _ hpow).trans_lt W.loss) he).2

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run
