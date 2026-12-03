import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

/-! # Alternating mixed stages from the chosen finite cubic

The state retains both distinguished elements and the full history of the
finite-field selector. A balanced preparation occurs before old generators,
points and weights for the cubic are fixed. The next request uses the other
colour, while the new ordinary coordinate is retained until its next turn.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedRoundPreparation MixedConstantChoice MixedAdaptiveTower
open TwoEndpointProjection Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U]
    [Algebra (AlgebraicClosure (ZMod p)) U] {S : Subring U} {i s : ℕ}

abbrev colour (i : ℕ) := decide (i%2=1)

theorem flip (i : ℕ) : colour (i+1) ≠ colour i := by
  by_cases h : i%2=1
  · simp [colour,h,show (i+1)%2≠1 by omega]
  · simp [colour,h,show (i+1)%2=1 by omega]

/-- The old selector's distinguished element is the active endpoint. -/
structure State (p : ℕ) [Fact p.Prime] {U : Type*} [Field U] [Algebra (AlgebraicClosure (ZMod p)) U]
    (S : Subring U) (i : ℕ) extends toBase : MixedAdaptiveTower.State p S i where
  retained : A
  retained_ne : (retained : U) ≠ 0
  lastRatio : A

def State.marked (Z : State p S i) : Stage U :=
  ⟨Z.A,fun c => if c = colour i then Z.endpoint else Z.retained,Z.lastRatio⟩

theorem State.active (Z : State p S i) : Z.marked.endpoint (colour i) = Z.endpoint := ite_eq_left rfl

theorem State.inactive (Z : State p S i) {c} (h : c ≠ colour i) : Z.marked.endpoint c = Z.retained := ite_eq_right h

theorem State.nonzero_at (Z : State p S i) (c : Bool) : (Z.marked.endpoint c : U) ≠ 0 := by
  by_cases h : c=colour i
  · subst c; rw [Z.active]; exact Z.nonzero
  · rw [Z.inactive h]; exact Z.retained_ne

def initial (k : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p))) [Finite k]
    (hc : ∀ z : k, algebraMap (AlgebraicClosure (ZMod p)) U z.val ∈ S)
    (e e' : S) (he : (e : U) ≠ 0) (he' : (e' : U) ≠ 0) : State p S 0 :=
  ⟨MixedAdaptiveTower.initial k hc e he,e',he',1⟩

/-- The finite balanced enlargement is used for all subsequent tag and
point choices in this round. It preserves the earlier constants and their
reservations. -/
def State.afterPreparation (Z : State p S i) (P : Stage U) (h : Preparation Z.marked P)
    (hf : (Subring.inclusion h.le).Finite) : MixedAdaptiveTower.State p S i :=
  { Z.toBase with
    A := P.ring
    inc := Z.inc.trans h.le
    finiteA := hf.comp Z.finiteA
    constants := fun z => h.le (Z.constants z)
    endpoint := P.endpoint (colour i)
    nonzero := (h.keep _).trans_ne (Z.nonzero_at _) }

structure Plan (Z : State p S i) (u : Fin s → S) (job : Option U) where
  prepared : Stage U
  before : Preparation Z.marked prepared
  finiteBefore : (Subring.inclusion before.le).Finite
  children : ∀ w, job = some w → Children (AlgebraicClosure (ZMod p)) p Z.marked prepared before.le w
  data : Prepared (Z.afterPreparation prepared before finiteBefore) u
  openPolynomial : MvPolynomial (Fin 4) (AlgebraicClosure (ZMod p))
  open_ne : openPolynomial ≠ 0

structure Choice (Z : State p S i) (u : Fin s → S) (job : Option U) extends Plan Z u job where
  chosen : Selected data openPolynomial

variable {Z : State p S i} {u : Fin s → S} {job : Option U} (Y : Choice Z u job)

def Choice.next : State p S (i+1) := by
  let v := Subring.inclusion Y.chosen.inc (Y.prepared.endpoint (colour (i+1)))
  have h0 : (v : U) ≠ 0 := (Y.before.keep _).trans_ne (Z.nonzero_at _)
  exact ⟨{Y.chosen.next with endpoint := v,nonzero := h0},Y.chosen.x,Y.chosen.x_ne,Y.chosen.y⟩

theorem Choice.coordinate : Y.next.marked.endpoint (colour i) = Y.chosen.x :=
  Y.next.inactive (Ne.symm (flip i))

theorem Choice.retained {c : Bool} (hc : c ≠ colour i) :
    (Y.next.marked.endpoint c : U) = Y.prepared.endpoint c := by
  have h : c = colour (i+1) := by
    have hn := flip i
    cases c <;> cases h0 : colour i <;> cases h1 : colour (i+1) <;> simp_all
  subst c; rw [Y.next.active]; rfl

/-- For the chosen affine component the sole extra geometrical assertion
needed here is continuation along either sheet over an active endpoint zero.
Normality of the complete ordinary presentation supplies it. -/
def Choice.Lifts : Prop :=
  ∀ P : Y.prepared.ring →+* AlgebraicClosure (ZMod p), P (Y.prepared.endpoint (colour i)) = 0 →
    (∃ Q : Y.chosen.A →+* AlgebraicClosure (ZMod p), Q.comp (Subring.inclusion Y.chosen.inc) = P ∧
      Q Y.chosen.x = 0) ∧
    (∃ Q : Y.chosen.A →+* AlgebraicClosure (ZMod p), Q.comp (Subring.inclusion Y.chosen.inc) = P ∧
      Q Y.chosen.y = 0)

theorem Choice.ordinary (hl : Y.Lifts) :
    Ordinary (AlgebraicClosure (ZMod p)) Y.prepared Y.next.marked (colour i) := by
  refine ⟨⟨Y.chosen.inc,(RingHom.Finite.to_isIntegral Y.chosen.finiteA)⟩,fun _ hc => Y.retained hc,?_,?_⟩
  · rw [Y.coordinate]; exact Y.chosen.split.symm
  · intro P hP
    rw [Y.coordinate]
    exact hl P hP

/-- Select the cubic after the particular prepared state, its open and
its finite labels are fixed. No preselection of a constant field is
required by the balanced schedule. -/
theorem choose [IsAlgClosed U] (P : Stage U) (h : Preparation Z.marked P)
    (hf : (Subring.inclusion h.le).Finite)
    (hc : ∀ w, job = some w → Children (AlgebraicClosure (ZMod p)) p Z.marked P h.le w)
    (d : Prepared (Z.afterPreparation P h hf) u)
    (H : MvPolynomial (Fin 4) (AlgebraicClosure (ZMod p))) (hH : H ≠ 0)
    (count : UniformEntin d.P Z.k d.weights.m d.weights.n) :
    ∃ Y : Choice Z u job, Y.prepared = P ∧ Y.openPolynomial = H := by
  obtain ⟨a⟩ := select d H hH count
  exact ⟨⟨⟨P,h,hf,hc,d,H,hH⟩,a⟩,rfl,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
