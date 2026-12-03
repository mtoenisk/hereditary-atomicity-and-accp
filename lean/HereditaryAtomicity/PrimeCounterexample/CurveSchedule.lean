import HereditaryAtomicity.PrimeCounterexample.CurveAmbient
import HereditaryAtomicity.CharTwoCounterexample.PoleLength
import HereditaryAtomicity.CharTwoCounterexample.Schedule
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import Mathlib.Basic.Denumerable

/-!
# Fair scheduling of the fixed-field curve

The first round is ordinary. Subsequent rounds are indexed by pairs consisting
of a previously constructed stage and an entry in its enumeration of primitive
endpoint multiples. The balanced step keeps the old endpoint and ratio, and
the next ordinary step divides that endpoint by its new ratio.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open HereditaryAtomicity.CharTwoCounterexample

variable {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {p : ℕ}

/-- The affine ring is embedded in the common separable closure. The endpoint
has distinct positive powers, as follows from its positive pole order. -/
structure Stage (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω] (p : ℕ) where
  ring : Subalgebra R Ω
  finite : Module.Finite R ring
  normal : IsIntegrallyClosed ring
  endpoint : ring
  ratio : ring
  primitive : ∀ y : Ω, y ^ p ≠ (endpoint : Ω)
  powers_injective : Function.Injective (fun n : ℕ => endpoint ^ n)

namespace Stage

variable (A : Stage R Ω p)

/-- Each request remembers divisibility in its own affine ring. -/
abbrev Request := {x : A.ring // A.endpoint ∣ x ∧ ∀ y : Ω, y ^ p ≠ (x : Ω)}

instance [Countable R] : Countable A.Request := by
  let := A.finite
  let : Countable A.ring := Schedule.countable_of_finiteType R A.ring
  infer_instance

/-- Powers with exponents congruent to one modulo p supply infinitely many
requests without making any assumption on the cardinality of the constants. -/
theorem requests_infinite (hp : 0 < p) : Infinite A.Request := by
  have he : (A.endpoint : Ω) ≠ 0 := fun hz => A.primitive 0 (by simp [hz, hp.ne'])
  let f (n : ℕ) : A.Request :=
    ⟨A.endpoint ^ (n * p + 1), dvd_pow_self _ (Nat.succ_ne_zero _), fun y hy => by
      change y ^ p = (A.endpoint : Ω) ^ (n*p+1) at hy
      apply A.primitive (y / (A.endpoint : Ω) ^ n)
      rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ he)), hy]
      simp only [pow_succ, ← pow_mul, mul_comm]⟩
  apply Infinite.of_injective f
  intro i j heq
  have hx : i * p + 1 = j * p + 1 := A.powers_injective (congrArg Subtype.val heq)
  exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hx)

/-- Every code is a genuine request and each stage request has just one
code. This avoids empty slots after the first ordinary step. -/
def enumerate [Countable R] [Fact p.Prime] : ℕ ≃ A.Request := by
  letI := A.requests_infinite (Fact.out : p.Prime).pos
  exact Classical.choice inferInstance

/-- Both affine inclusion and divisibility of the old endpoint in the later
stage are needed to preserve eligibility. -/
structure Refines (A B : Stage R Ω p) : Prop where
  le : A.ring ≤ B.ring
  endpoint_dvd : ∃ c : B.ring, (A.endpoint : Ω) = (B.endpoint : Ω) * (c : Ω)

theorem Refines.refl : A.Refines A := ⟨le_rfl, 1, by simp⟩

variable {A} {B C : Stage R Ω p}

theorem Refines.trans (h : A.Refines B) (g : B.Refines C) : A.Refines C := by
  obtain ⟨c, hc⟩ := h.endpoint_dvd
  obtain ⟨d, hd⟩ := g.endpoint_dvd
  exact ⟨h.le.trans g.le, d * Subalgebra.inclusion g.le c,
    by simpa only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, mul_assoc] using
      hc.trans (congrArg (· * (c : Ω)) hd)⟩

theorem Refines.request (h : A.Refines B) (x : A.Request) :
    ∃ y : B.Request, (y.val : Ω) = (x.val : Ω) := by
  obtain ⟨d, hd⟩ := h.endpoint_dvd
  obtain ⟨c, hc⟩ := x.property.1
  refine ⟨⟨Subalgebra.inclusion h.le x.val, ⟨d * Subalgebra.inclusion h.le c, ?_⟩,
    x.property.2⟩, rfl⟩
  apply Subtype.ext
  change (x.val : Ω) = (B.endpoint : Ω) * ((d : Ω) * (c : Ω))
  rw [hc, Subalgebra.coe_mul, hd, mul_assoc]

/-- The affine data retained from an actual balanced repair. -/
structure Split (A B : Stage R Ω p) (w : Ω) : Prop where
  le : A.ring ≤ B.ring
  endpoint_eq : (B.endpoint : Ω) = (A.endpoint : Ω)
  ratio_eq : (B.ratio : Ω) = (A.ratio : Ω)
  children : ∃ (b c : B.ring) (m n : ℕ),
    (b : Ω) * (c : Ω) = w ∧ ¬ p ∣ m ∧ p ∣ m + n ∧ b ^ m + c ^ n = 1

theorem Split.refines {w : Ω} (h : A.Split B w) : A.Refines B :=
  ⟨h.le, 1, by simpa using h.endpoint_eq.symm⟩

/-- The ordinary step records the new ratio in its target ring. -/
structure Ordinary (A B : Stage R Ω p) : Prop where
  le : A.ring ≤ B.ring
  recurrence : (A.endpoint : Ω) = (B.endpoint : Ω) * (B.ratio : Ω)

theorem Ordinary.refines (h : A.Ordinary B) : A.Refines B := ⟨h.le, B.ratio, h.recurrence⟩

end Stage

variable [Countable R] [Fact p.Prime]
variable {σ : Type*} (view : σ → Stage R Ω p)

/-- The request of round zero is absent. At round n+1 the first component
of the unpaired index is at most n, so the stage already exists. -/
def job : (n : ℕ) → (Fin (n + 1) → σ) → Option Ω
  | 0, _ => none
  | n+1, hist =>
    let source := hist ⟨(Nat.unpair n).1, by have := Nat.unpair_left_le n; omega⟩
    some (((view source).enumerate (Nat.unpair n).2).val : Ω)

private def iterate (seed : σ) (next : ∀ n : ℕ, (Fin (n + 1) → σ) → σ) : ℕ → σ
  | 0 => seed
  | n+1 => next n (fun i => iterate seed next i.val)
termination_by n => n
decreasing_by exact i.isLt

/-- A complete run of the ordinary and balanced choices. The stage and
prepared stage are actual embeddings inside the common field. -/
structure Run (view : σ → Stage R Ω p) where
  stage : ℕ → σ
  prepared : ℕ → σ
  before : ∀ n, (view (stage n)).Refines (view (prepared n))
  frozen_endpoint : ∀ n, ((view (prepared n)).endpoint : Ω) = (view (stage n)).endpoint
  frozen_ratio : ∀ n, ((view (prepared n)).ratio : Ω) = (view (stage n)).ratio
  ordinary : ∀ n, (view (prepared n)).Ordinary (view (stage (n+1)))
  served : ∀ j (f : (view (stage j)).Request),
    let n := Nat.pair j ((view (stage j)).enumerate.symm f) + 1
    (view (stage n)).Split (view (prepared n)) (f.val : Ω)

/-- Construct the run from local choices. A caller can use enriched states
carrying pole, fibre and degree data and retain the exact ordinary and repair
functions chosen by the geometric existence proofs. -/
theorem exists_run (seed : σ) (ordinary : ℕ → σ → σ)
    (repair : ℕ → (s : σ) → (view s).Request → σ)
    (ho : ∀ n s, (view s).Ordinary (view (ordinary n s)))
    (hb : ∀ n s (f : (view s).Request), (view s).Split (view (repair n s f)) (f.val : Ω)) :
    ∃ T : Run view, T.stage 0 = seed ∧ T.prepared 0 = seed ∧
      (∀ n, T.stage (n+1) = ordinary n (T.prepared n)) ∧
      ∀ n w, job view n (fun i => T.stage i) = some w →
        ∃ f : (view (T.stage n)).Request,
          (f.val : Ω) = w ∧ T.prepared n = repair n (T.stage n) f := by
  classical
  let prepare (n : ℕ) (s : σ) (q : Option Ω) : σ :=
    if h : ∃ f : (view s).Request, q = some (f.val : Ω) then
      repair n s h.choose else s
  have hp (n : ℕ) (s : σ) (q : Option Ω) :
      (view s).Refines (view (prepare n s q)) ∧
      ((view (prepare n s q)).endpoint : Ω) = (view s).endpoint ∧
      ((view (prepare n s q)).ratio : Ω) = (view s).ratio := by
    by_cases h : ∃ f : (view s).Request, q = some (f.val : Ω)
    · have hs : prepare n s q = repair n s h.choose := by simp only [prepare, dite_eq_left h]
      rw [hs]
      have hsplit := hb n s h.choose
      exact ⟨hsplit.refines, hsplit.endpoint_eq, hsplit.ratio_eq⟩
    · have hs : prepare n s q = s := by simp only [prepare, dite_eq_right h]
      rw [hs]
      exact ⟨Stage.Refines.refl _, rfl, rfl⟩
  let stages := iterate seed (fun n h => ordinary n (prepare n (h (Fin.last n)) (job view n h)))
  let q (n : ℕ) := job view n (fun i => stages i)
  let plus (n : ℕ) := prepare n (stages n) (q n)
  have hs0 : stages 0 = seed := iterate.eq_1 ..
  have hstep (n : ℕ) : stages (n+1) = ordinary n (plus n) := iterate.eq_2 ..
  have hOrd (n : ℕ) : (view (plus n)).Ordinary (view (stages (n+1))) := hstep n ▸ ho n (plus n)
  have hRef {i n : ℕ} (hin : i ≤ n) : (view (stages i)).Refines (view (stages n)) := by
    induction n, hin using Nat.le_induction with
    | base => exact Stage.Refines.refl _
    | succ n _ ih => exact (ih.trans (hp n _ _).1).trans (hOrd n).refines
  have hqreq (n : ℕ) (w : Ω) (hw : q n = some w) :
      ∃ f : (view (stages n)).Request, (f.val : Ω) = w := by
    cases n with
    | zero => cases hw
    | succ n =>
      let j := (Nat.unpair n).1
      let f := (view (stages j)).enumerate (Nat.unpair n).2
      have heq : (f.val : Ω) = w := Option.some.inj hw
      obtain ⟨g, hg⟩ := (hRef (i := j) (n := n+1) (by
        dsimp [j]; have := Nat.unpair_left_le n; omega)).request f
      exact ⟨g, hg.trans heq⟩
  have hused (n : ℕ) (w : Ω) (hw : q n = some w) :
      ∃ f : (view (stages n)).Request, (f.val : Ω) = w ∧ plus n = repair n (stages n) f := by
    obtain ⟨g, hg⟩ := hqreq n w hw
    have h : ∃ f : (view (stages n)).Request, q n = some (f.val : Ω) := ⟨g, hg ▸ hw⟩
    refine ⟨h.choose, Option.some.inj (h.choose_spec.symm.trans hw), ?_⟩
    simp only [plus, prepare, dite_eq_left h]
  have hserved (j : ℕ) (f : (view (stages j)).Request) :
      let n := Nat.pair j ((view (stages j)).enumerate.symm f) + 1
      (view (stages n)).Split (view (plus n)) (f.val : Ω) := by
    let n := Nat.pair j ((view (stages j)).enumerate.symm f) + 1
    have hw : q n = some (f.val : Ω) := by
      let read (ij : ℕ × ℕ) : Ω := ((view (stages ij.1)).enumerate ij.2).val
      change some (read (Nat.unpair (Nat.pair j ((view (stages j)).enumerate.symm f)))) = _
      rw [Nat.unpair_pair]
      simp [read]
    obtain ⟨g, hg, hr⟩ := hused n _ hw
    change (view (stages n)).Split (view (plus n)) (f.val : Ω)
    rw [hr, ← hg]
    exact hb n _ g
  refine ⟨⟨stages, plus, fun n => (hp n _ _).1, fun n => (hp n _ _).2.1,
    fun n => (hp n _ _).2.2, hOrd, hserved⟩, hs0, ?_, hstep, hused⟩
  have hnone : q 0 = none := rfl
  simp [plus, prepare, hnone, hs0]

namespace Run

variable {view} (T : Run view)

/-- Endpoints telescope in the common field, including the balanced steps. -/
theorem recurrence (n : ℕ) : ((view (T.stage n)).endpoint : Ω) =
    (view (T.stage (n+1))).endpoint * ((view (T.stage (n+1))).ratio : Ω) :=
  (T.frozen_endpoint n).symm.trans (T.ordinary n).recurrence

/-- All prepared and ordinary rings embed in the union of the ordinary stages. -/
def rings : ℕ →o Subalgebra R Ω :=
  ⟨fun i => (view (T.stage i)).ring,
    monotone_nat_of_le_succ fun n => (T.before n).le.trans (T.ordinary n).le⟩

abbrev domain := StageUnion.ring T.rings

theorem prepared_le (n : ℕ) : (view (T.prepared n)).ring ≤ T.domain :=
  (T.ordinary n).le.trans (le_iSup (fun i => T.rings i) (n+1))

/-- A primitive multiple arising in a balanced stage is also served. -/
theorem serves_prepared (j : ℕ) (f : (view (T.prepared j)).Request) :
    ∃ n > j, (view (T.stage n)).Split (view (T.prepared n)) (f.val : Ω) := by
  obtain ⟨g, hg⟩ := (T.ordinary j).refines.request f
  let code := (view (T.stage (j+1))).enumerate.symm g
  refine ⟨Nat.pair (j+1) code + 1, ?_, hg ▸ T.served (j+1) g⟩
  have := Nat.left_le_pair (j+1) code
  omega

/-- The endpoint sequence and the ordinary ratios, as elements of the union. -/
def endpoint (n : ℕ) : T.domain := StageUnion.inclusion T.rings n (view (T.stage n)).endpoint

def ratio (n : ℕ) : T.domain := StageUnion.inclusion T.rings (n+1) (view (T.stage (n+1))).ratio

theorem endpoint_eq_mul_ratio (n : ℕ) : T.endpoint n = T.endpoint (n+1) * T.ratio n :=
  Subtype.ext (T.recurrence n)

/-- The geometric positive-size estimate for ordinary ratios makes the
endpoint ideals a strict chain in this very union. -/
theorem strict_endpoint_chain (L : NonnegativeAdditiveLength T.domain)
    (hpositive : ∀ n, 0 < L.degree (T.ratio n)) :
    StrictMono (fun n => Ideal.span {T.endpoint n}) ∧ ¬ WfDvdMonoid T.domain := by
  apply endpoint_chain L T.endpoint T.ratio _ hpositive T.endpoint_eq_mul_ratio
  intro n hn
  exact (view (T.stage n)).primitive 0 (by
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val hn).symm)

theorem integral : Algebra.IsIntegral R T.domain := by
  apply StageUnion.integral
  intro n
  let : Module.Finite R (T.rings n) := (view (T.stage n)).finite
  infer_instance

theorem normal : IsIntegrallyClosed T.domain :=
  StageUnion.integrallyClosed T.rings (fun n => (view (T.stage n)).normal)

/-- Numerator and denominator of every element of the fraction field of the
union occur in a common ordinary stage. -/
theorem fraction_at_stage (z : FractionRing T.domain) :
    ∃ n, ∃ a b : T.rings n, b ≠ 0 ∧ z =
      algebraMap T.domain _ (StageUnion.inclusion T.rings n a) /
        algebraMap T.domain _ (StageUnion.inclusion T.rings n b) := by
  classical
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective T.domain z
  obtain ⟨n, hn⟩ := StageUnion.exists_stage T.rings {u, v}
  refine ⟨n, ⟨u, hn _ (by simp)⟩, ⟨v, hn _ (by simp)⟩, ?_, huv.symm⟩
  intro h
  apply nonZeroDivisors.ne_zero hv
  exact Subtype.ext (congrArg (fun x : T.rings n => (x : Ω)) h)

end Run
end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
