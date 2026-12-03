import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun

/-! # Recovering both half-stages of a certified adaptive tower -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
variable {ha : Algebra.adjoin ℤ (Set.range a) = ⊤} {Q : (i : ℕ) → State p S i → Type*}
variable {G : Policy u a ha Q}

def Round.ordinaryWitness {i : ℕ} {Z : State p S i} (v : Q i Z) (R : Round u a ha Z)
    (hr : R.prep.request = G.request i Z v R.prep.T) (ready : G.ready i Z v R.prep)
    (eq : R.H = (G.openEq i Z v R.prep ready).val) : Q (i+1) R.chosen.next := by
  rcases R with ⟨B,hJ,H,hH,Y⟩
  change B.request = G.request i Z v B.T at hr
  change G.ready i Z v B at ready
  change H = (G.openEq i Z v B ready).val at eq
  change Q (i+1) Y.next
  subst H
  exact G.propagate i Z v B hr hJ ready Y

/-- Invariants of the intervening ordinary ring, before the possible
balanced repair. Its chosen coordinates and its irreducible fibres are
the ones already stored in the same certified trajectory. -/
def CertifiedRun.ordinaryWitness (V : CertifiedRun G) (i : ℕ) : Q (i+1) (V.round i).chosen.next :=
  (V.round i).ordinaryWitness (V.witness i) (V.requested i) (V.ready i) (V.open_eq i)

/-- The half-indexed arithmetic carriers of the same witness. -/
def Run.halves (V : Run (p := p) (u := u) (a := a) (ha := ha)) (n : ℕ) : Subring U :=
  if n % 2 = 0 then V.ring (n/2) else (V.round (n/2)).chosen.A

@[simp] theorem Run.halves_even (V : Run (p := p) (u := u) (a := a) (ha := ha)) (i : ℕ) :
    V.halves (2*i) = V.ring i := by simp [Run.halves]

@[simp] theorem Run.halves_odd (V : Run (p := p) (u := u) (a := a) (ha := ha)) (i : ℕ) :
    V.halves (2*i+1) = (V.round i).chosen.A := by
  rw [Run.halves,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

theorem Run.halves_increasing (V : Run (p := p) (u := u) (a := a) (ha := ha)) :
    Monotone V.halves := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
  · rw [V.halves_even,V.halves_odd]
    change (V.state i).A ≤ (V.round i).chosen.A
    exact (V.round i).chosen.inc
  · rw [show 2*i+1+1=2*(i+1) by omega,V.halves_even,V.halves_odd]
    change _ ≤ (V.state (i+1)).A
    rw [V.next_eq i]
    exact (V.post i).inc

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
