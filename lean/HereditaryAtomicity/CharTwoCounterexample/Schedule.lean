import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scheduling the finite work of the characteristic-two tower

Round `n` draws at most one eligible request from a stage already available at
that round. In the curve-recovery construction the request type can contain nonconstant elements to mark
and nonsquares above the size threshold to factor. Marked nonconstant functions
have finite zero fibres. The seed request is the nonconstant endpoint itself.
Every request is revisited beyond any prescribed delay. Given the finite lifts
of the marked zero fibres at each stage, their union is a finite list of points
to protect. Étaleness over this list is a condition on the geometric successor
construction.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

namespace Schedule

universe u v

/-- Finite-stage affine algebras over finite or countable constants admit the
enumerations used by the scheduler. -/
theorem countable_of_finiteType (k B : Type*) [CommSemiring k] [CommSemiring B]
    [Algebra k B] [Countable k] [h : Algebra.FiniteType k B] : Countable B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let : Countable (MvPolynomial (Fin n) k) := AddMonoidAlgebra.coeff_injective.countable
  exact hf.countable

variable (A : ℕ → Type u) [∀ i, Countable (A i)]

private noncomputable def readJob (key : ℕ × ℕ) : Option (Σ i, A i) :=
  ((Encodable.ofCountable (A key.1)).decode (Nat.unpair key.2).1).map (Sigma.mk key.1)

/-- Read one request from a countable stage. The unused component of the inner
pair repeats the request, so that auxiliary data are allowed to appear later. -/
noncomputable def job (round : ℕ) : Option (Σ i, A i) :=
  readJob A (Nat.unpair round)

/-- Reading round `n` only needs the stage at the index `(Nat.unpair n).1 ≤ n`. -/
theorem job_stage_le {round : ℕ} {request : Σ i, A i}
    (h : job A round = some request) : request.1 ≤ round := by
  obtain ⟨stage, key, heq⟩ : ∃ i k, Nat.unpair round = (i, k) := ⟨_, _, rfl⟩
  simp only [job, heq, readJob] at h
  obtain ⟨x, _, hx⟩ := Option.map_eq_some_iff.mp h
  rw [← hx]
  simpa [heq] using Nat.unpair_left_le round

/-- Every request is offered again on a round at or beyond any availability date. -/
theorem exists_job_after (stage : ℕ) (x : A stage) (date : ℕ) :
    ∃ round ≥ date, job A round = some ⟨stage, x⟩ := by
  let code := (Encodable.ofCountable (A stage)).encode x
  refine ⟨Nat.pair stage (Nat.pair code date),
    (Nat.right_le_pair code date).trans (Nat.right_le_pair stage _), ?_⟩
  rw [job, Nat.unpair_pair]
  simp only [readJob, Nat.unpair_pair, code]
  rw [(Encodable.ofCountable (A stage)).encodek x]
  rfl

/-- The permanent list consists of the seed request and the finitely many
requests read up to and including this round. -/
noncomputable def marks (seed : A 0) (round : ℕ) : Finset (Σ i, A i) := by
  classical
  exact insert ⟨0, seed⟩ ((Finset.range (round + 1)).biUnion fun n => (job A n).toFinset)

theorem seed_mem_marks (seed : A 0) (round : ℕ) : ⟨0, seed⟩ ∈ marks A seed round := by
  classical
  simp [marks]

theorem marks_mono (seed : A 0) : Monotone (marks A seed) := by
  classical
  intro r s hrs x hx
  simp only [marks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  exact hx.imp_right fun ⟨n, hn, h⟩ => ⟨n, lt_of_lt_of_le hn (Nat.succ_le_succ hrs), h⟩

/-- A mark from a positive-index stage can only have arrived after that stage exists. -/
theorem stage_le_of_mem_marks {seed : A 0} {round : ℕ} {request : Σ i, A i}
    (h : request ∈ marks A seed round) : request.1 ≤ round := by
  classical
  simp only [marks, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    Option.mem_toFinset, Option.mem_def] at h
  rcases h with rfl | ⟨n, hn, hj⟩
  · exact Nat.zero_le _
  · exact (job_stage_le A hj).trans (Nat.le_of_lt_succ hn)

/-- A request eventually remains marked, even if one waits for a later scalar
or a later conductor before using its fibre. -/
theorem eventually_mem_marks (seed : A 0) (stage : ℕ) (x : A stage) (date : ℕ) :
    ∃ t ≥ date, ∀ n ≥ t, ⟨stage, x⟩ ∈ marks A seed n := by
  obtain ⟨t, ht, hjob⟩ := exists_job_after A stage x date
  refine ⟨t, ht, fun n hn => marks_mono A seed hn ?_⟩
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self _), by simp [hjob]⟩

/-- All lifts in the current stage of the permanently marked zero fibres.
`fibre` is only requested for marks born at already constructed stages. -/
noncomputable def protectedPoints (seed : A 0) {P : ℕ → Type v}
    (fibre : ∀ (round : ℕ) (request : Σ i, A i), request.1 ≤ round → Finset (P round))
    (round : ℕ) : Finset (P round) := by
  classical
  exact (marks A seed round).attach.biUnion fun x =>
    fibre round x.1 (stage_le_of_mem_marks A x.2)

theorem fibre_subset_protectedPoints (seed : A 0) {P : ℕ → Type v}
    (fibre : ∀ (round : ℕ) (request : Σ i, A i), request.1 ≤ round → Finset (P round))
    {round : ℕ} {request : Σ i, A i} (h : request ∈ marks A seed round) :
    fibre round request (stage_le_of_mem_marks A h) ⊆ protectedPoints A seed fibre round := by
  classical
  intro point hp
  exact Finset.mem_biUnion.mpr ⟨⟨request, h⟩, Finset.mem_attach _ _, hp⟩

section Successors

variable {Stage : Type u} (Request : Stage → Type v) [∀ s, Countable (Request s)]

/-- Read a tagged request using only the stages that have already been chosen. -/
noncomputable def prefixJob {n : ℕ} (history : Fin (n + 1) → Stage) :
    Option (Σ s, Request s) :=
  let stage := history ⟨(Nat.unpair n).1, Nat.lt_succ_of_le (Nat.unpair_left_le n)⟩
  ((Encodable.ofCountable (Request stage)).decode (Nat.unpair (Nat.unpair n).2).1).map
    (Sigma.mk stage)

private theorem prefixJob_eq_job (stages : ℕ → Stage) (n : ℕ) :
    prefixJob Request (n := n) (fun i => stages i) =
      (job (fun i => Request (stages i)) n).map (fun x => ⟨stages x.1, x.2⟩) := by
  simp only [prefixJob, job, readJob, Option.map_map]
  rfl

/-- Each recursive call supplies one of the stages in the finite prefix. -/
private def buildStages (seed : Stage) (choose : ∀ n, (Fin (n + 1) → Stage) → Stage) :
    ℕ → Stage
  | 0 => seed
  | n + 1 => choose n (fun i => buildStages seed choose i.val)
termination_by n => n
decreasing_by exact i.isLt

/-- A finite history starts at the prescribed seed, and each later entry
satisfies the successor relation on precisely the earlier entries and their job. -/
def ValidPrefix (seed : Stage)
    (Step : ∀ n, (Fin (n + 1) → Stage) → Option (Σ s, Request s) → Stage → Prop)
    {n : ℕ} (history : Fin (n + 1) → Stage) : Prop :=
  history 0 = seed ∧ ∀ i : Fin n,
    let old : Fin (i.val + 1) → Stage := fun j =>
      history ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ i.isLt.le)⟩
    Step i.val old (prefixJob Request old) (history i.succ)

/-- A one-step existence proof with access only to the constructed prefix
and its selected request yields an infinite sequence of valid steps. It only
requires a successor on histories whose seed and previous steps are valid. At every
availability date, each request from any particular stage is eventually passed
to a successor. The predicate `Step` may express the endpoint recurrence,
preservation of marks, and the finite covers required on that round. -/
theorem exists_fair_successors (seed : Stage)
    (Step : ∀ n, (Fin (n + 1) → Stage) → Option (Σ s, Request s) → Stage → Prop)
    (hstep : ∀ n history, ValidPrefix Request seed Step history →
      ∃ t, Step n history (prefixJob Request history) t) :
    ∃ stages : ℕ → Stage, stages 0 = seed ∧
      (∀ n, Step n (fun i => stages i) (prefixJob Request (n := n) (fun i => stages i))
        (stages (n + 1))) ∧
      ∀ i (x : Request (stages i)) (date : ℕ), ∃ n ≥ date,
        prefixJob Request (n := n) (fun i => stages i) = some ⟨stages i, x⟩ := by
  classical
  let choose (n : ℕ) (history : Fin (n + 1) → Stage) :=
    if h : ValidPrefix Request seed Step history then Classical.choose (hstep n history h)
    else seed
  let stages := buildStages seed choose
  have hzero : stages 0 = seed := buildStages.eq_1 ..
  refine ⟨stages, hzero, ?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hv : ValidPrefix Request seed Step (n := n) (fun i => stages i) :=
        ⟨hzero, fun i => ih i.val i.isLt⟩
      rw [show stages (n + 1) = choose n (fun i => stages i) from buildStages.eq_2 ..]
      simp only [choose, dite_eq_left hv]
      exact Classical.choose_spec (hstep n _ hv)
  · intro i x date
    obtain ⟨n, hn, hj⟩ := exists_job_after (fun j => Request (stages j)) i x date
    exact ⟨n, hn, by rw [prefixJob_eq_job, hj]; rfl⟩

end Successors

end Schedule

/-- A dyadic budget for the accumulated pole loss gives a lower bound at
every prefix, including the unused portion of the budget. -/
theorem endpointSize_bounds_of_loss_budget
    (M : ℕ → ℕ) (e : ℕ → ℚ) (ε : ℚ) (hε₀ : 0 ≤ ε) (hε₇ : ε ≤ 7)
    (hM : ∀ n, 14 * (2 : ℚ) ^ n ≤ ε * (M n : ℚ)) (h₀ : e 0 = 7)
    (hstep : ∀ n, e (n + 1) = e n * (1 - 1 / (M n : ℚ))) (n : ℕ) :
    7 - ε + ε / (2 : ℚ) ^ n ≤ e n ∧ e n ≤ 7 := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have hpow : 0 < (2 : ℚ) ^ n := by positivity
    have hpos : (0 : ℚ) < M n := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hε₀ hn, hM n]
    have hdrop : e n / (M n : ℚ) ≤ ε / (2 : ℚ) ^ (n + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity), pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih.2 hpow.le, hM n]
    have hmargin : ε / (2 : ℚ) ^ n = 2 * (ε / (2 : ℚ) ^ (n + 1)) := by
      rw [pow_succ]
      ring
    have hepos : 0 ≤ e n := le_trans
      (add_nonneg (sub_nonneg.mpr hε₇) (div_nonneg hε₀ hpow.le)) ih.1
    have hdrop₀ : 0 ≤ e n / (M n : ℚ) := div_nonneg hepos hpos.le
    rw [hstep, mul_sub, mul_one, mul_one_div]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- The ordinary degree floor `14 * 2 ^ n` keeps each endpoint above six. -/
theorem endpointSize_bounds_of_degree_growth
    (M : ℕ → ℕ) (e : ℕ → ℚ)
    (hM : ∀ n, 14 * 2 ^ n ≤ M n) (h₀ : e 0 = 7)
    (hstep : ∀ n, e (n + 1) = e n * (1 - 1 / (M n : ℚ))) (n : ℕ) :
    6 + 1 / (2 : ℚ) ^ n ≤ e n ∧ e n ≤ 7 := by
  have hdeg (i : ℕ) : 14 * (2 : ℚ) ^ i ≤ 1 * (M i : ℚ) := by
    rw [one_mul]
    exact_mod_cast hM i
  convert endpointSize_bounds_of_loss_budget M e 1 (by norm_num)
    (by norm_num) hdeg h₀ hstep n using 2
  norm_num

theorem six_lt_endpointSize_of_degree_growth
    (M : ℕ → ℕ) (e : ℕ → ℚ)
    (hM : ∀ n, 14 * 2 ^ n ≤ M n) (h₀ : e 0 = 7)
    (hstep : ∀ n, e (n + 1) = e n * (1 - 1 / (M n : ℚ))) (n : ℕ) :
    6 < e n :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity))
    (endpointSize_bounds_of_degree_growth M e hM h₀ hstep n).1

/-- Doubling the degree floor gives the same uniform margin `1/2` above
six for every endpoint. -/
theorem uniform_endpointSize_of_degree_growth
    (M : ℕ → ℕ) (e : ℕ → ℚ)
    (hM : ∀ n, 28 * 2 ^ n ≤ M n) (h₀ : e 0 = 7)
    (hstep : ∀ n, e (n + 1) = e n * (1 - 1 / (M n : ℚ))) (n : ℕ) :
    13 / 2 < e n ∧ e n ≤ 7 := by
  have hdeg (i : ℕ) : 14 * (2 : ℚ) ^ i ≤ (1 / 2) * (M i : ℚ) := by
    have hi : 28 * (2 : ℚ) ^ i ≤ M i := by exact_mod_cast hM i
    linarith
  obtain ⟨hl, hu⟩ := endpointSize_bounds_of_loss_budget M e (1 / 2) (by norm_num)
    (by norm_num) hdeg h₀ hstep n
  refine ⟨?_, hu⟩
  have htail : (0 : ℚ) < (1 / 2) / (2 : ℚ) ^ n := by positivity
  linarith

end HereditaryAtomicity.CharTwoCounterexample
