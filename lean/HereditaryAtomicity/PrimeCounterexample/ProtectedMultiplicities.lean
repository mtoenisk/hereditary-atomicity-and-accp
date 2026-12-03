import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Protected zeros of a fixed dividend

The degree over the seed coordinate is constant under contraction. Once every
zero of a fixed dividend has protected seed degree, étaleness preserves its
multiplicity over each successor. Surjectivity on the zero fibre makes the
largest multiplicity independent of how late a protected cutoff is chosen.
-/

namespace HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-- The first protection stage can be taken to be the larger of the starting
stage and the largest seed degree of an original zero minus one. At all later
stages the *set* of zero multiplicities agrees with that at the cutoff. -/
theorem frozen_multiplicities {Z : ℕ → Type*} [∀ i, Fintype (Z i)]
    (degree order : ∀ i, Z i → ℕ) (down : ∀ i, Z (i+1) → Z i)
    (honto : ∀ i, Function.Surjective (down i))
    (hdegree : ∀ i P, degree (i+1) P = degree i (down i P))
    (horder : ∀ i P, degree i (down i P) ≤ i+1 → order (i+1) P = order i (down i P))
    (j : ℕ) :
    let c := max j (Finset.univ.sup (degree j) - 1)
    (∀ P : Z c, degree c P ≤ c+1) ∧
      (∀ i ≥ c, Set.range (order i) = Set.range (order c)) := by
  classical
  let d := Finset.univ.sup (degree j)
  let c := max j (d - 1)
  have hc : j ≤ c := Nat.le_max_left _ _
  have hd : d ≤ c+1 := by have := Nat.le_max_right j (d-1); dsimp only [c]; omega
  have hbound (i) (hi : j ≤ i) (P : Z i) : degree i P ≤ d := by
    induction i, hi using Nat.le_induction with
    | base => exact Finset.le_sup (s := Finset.univ) (f := degree j) (Finset.mem_univ P)
    | succ i _ ih => exact (hdegree i P).le.trans (ih (down i P))
  refine ⟨fun P => (hbound c hc P).trans hd, ?_⟩
  intro i hi
  change c ≤ i at hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h (P : Z (i+1)) : order (i+1) P = order i (down i P) :=
      horder i P (((hbound i (hc.trans hi) _).trans hd).trans (Nat.succ_le_succ hi))
    rw [← ih]
    ext r
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨down i P, (h P).symm⟩
    · rintro ⟨P, rfl⟩
      obtain ⟨Q, rfl⟩ := honto i P
      exact ⟨Q, h Q⟩

/-- On a nonempty zero fibre the cutoff maximum is positive and attained on
every later zero fibre. -/
theorem max_multiplicity_after_cutoff {Z : ℕ → Type*} [∀ i, Fintype (Z i)]
    (order : ∀ i, Z i → ℕ) (c : ℕ) [Nonempty (Z c)]
    (hpos : ∀ P : Z c, 0 < order c P)
    (hfreeze : ∀ i ≥ c, Set.range (order i) = Set.range (order c)) :
    let R := Finset.univ.sup (order c)
    0 < R ∧ ∀ i ≥ c, IsGreatest (Set.range (order i)) R := by
  classical
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨Classical.choice ‹Nonempty (Z c)›, Finset.mem_univ _⟩ (order c)
  refine ⟨(hpos P).trans_eq hP.symm, fun i hi => ?_⟩
  rw [hfreeze i hi]
  refine ⟨⟨P, hP.symm⟩, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact Finset.le_sup (s := Finset.univ) (f := order c) (Finset.mem_univ Q)

/-- The manuscript's two numerical cutoff tests imply the bounds required by
ordinary descent, at every later ordinary round. -/
theorem ordinary_bounds_of_round_cutoff {c R i m M : ℕ} {topSize endpointSize : ℝ}
    (hR : R ≤ 2^(c+3)) (hsize : 2*topSize ≤ 7*c) (hi : c < i) (hm : i ≤ m)
    (hM : 2^(i+3)*m < M) (he : 7 < endpointSize) :
    2*m*R ≤ M ∧ 2*topSize < m*endpointSize := by
  have h2R : 2*R ≤ 2^(i+3) := calc
    _ ≤ 2 * 2^(c+3) := Nat.mul_le_mul_left 2 hR
    _ = 2^(c+3+1) := by rw [pow_succ 2 (c+3), Nat.mul_comm]
    _ ≤ 2^(i+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmi : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt (hi.trans_le hm))
  constructor
  · calc
      2*m*R = (2*R)*m := by ac_rfl
      _ ≤ 2^(i+3)*m := Nat.mul_le_mul_right m h2R
      _ ≤ M := hM.le
  · calc
      2*topSize ≤ 7*c := hsize
      _ < 7*m := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hi.trans_le hm)) (by norm_num)
      _ < m*endpointSize := by linarith only [mul_lt_mul_of_pos_left he hmi]

end HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
