import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveRepairs

/-! # Idle rounds of the arithmetic marked scheduler -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedRoundPreparation MixedConstantChoice MixedSpecialization
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ s : ℕ} {u : Fin s → S}

/-- The fair run has its actual identity refinement on every idle round. This
retains the full balanced cutoff at all rounds, including those without a job. -/
theorem exists_fair_run_with_idle [IsAlgClosed U] [Countable U] (hℓ : 0 < ℓ)
    (Q : ∀ i, Stage p S ℓ i → Type*) (start : Stage p S ℓ 0) (v₀ : Q 0 start)
    (eligible : ∀ i, Stage p S ℓ i → U → Prop)
    (accept : ∀ i (Z : Stage p S ℓ i), Q i Z → Round Z u → Prop)
    (served : ∀ i (Z : Stage p S ℓ i) (R : Round Z u), U → Refinement R.selected.next.base → Prop)
    (prepare : ∀ i (Z : Stage p S ℓ i) (v : Q i Z),
      ∃ (B : Prepared Z.base u) (q : ℕ) (H : MvPolynomial (Fin 4) (ConstantClosure p)),
        B.weights.m = ℓ*q ∧ IdealEndpointTaggedSpecialization.labelPeriod B.P Z.base.k ∣ q ∧ H ≠ 0 ∧
        UniformEntin B.P Z.base.k B.weights.m B.weights.n ∧
        ∀ Y : Selected Z B q H, accept i Z v ⟨B,q,H,Y⟩ ∧ Nonempty (Q (i+1) Y.next))
    (repair : ∀ i (Z : Stage p S ℓ i) (v : Q i Z) (R : Round Z u), accept i Z v R →
      ∀ z, eligible i Z z → ∃ P : Refinement R.selected.next.base, served i Z R z P ∧
        Nonempty (Q (i+1) (R.selected.next.after hℓ P))) :
    ∃ (V : Run p u hℓ) (v : ∀ i, Q i (V.state i)) (job : ℕ → Option U),
      V.state 0 = start ∧ (∀ i, accept i (V.state i) (v i) (V.round i)) ∧
      (∀ i, job i = none → V.post i = Refinement.identity _) ∧
      (∀ i z, job i = some z → served i (V.state i) (V.round i) z (V.post i)) ∧
      (∀ i z, job i = some z → eligible i (V.state i) z) ∧
      (∀ i j z, job i = some z → job j = some z → i=j) ∧
      ∀ z, (∃ j, ∀ i ≥ j, eligible i (V.state i) z) → ∃ i, job i = some z := by
  let X (i : ℕ) := (Z : Stage p S ℓ i) × Q i Z
  let ok (i : ℕ) (x : X i) := eligible i x.1
  let act (i : ℕ) (x : X i) (job : Option U) :=
    (R : Round x.1 u) × (P : Refinement R.selected.next.base) ×
      {v : Q (i+1) (R.selected.next.after hℓ P) // accept i x.1 x.2 R ∧ (job=none → P=Refinement.identity _) ∧
        ∀ z, job=some z → served i x.1 R z P}
  let next (i : ℕ) (x : X i) (job : Option U) (c : act i x job) : X (i+1) :=
    ⟨c.1.selected.next.after hℓ c.2.1,c.2.2.val⟩
  obtain ⟨T,h₀⟩ := FairMixedSchedule.exists_history ok act next (⟨start,v₀⟩ : X 0) (by
    intro i x job valid
    obtain ⟨B,q,H,hm,ht,hH,hc,hY⟩ := prepare i x.1 x.2
    obtain ⟨Y⟩ := select x.1 B q H hℓ hm ht hH hc
    obtain ⟨good,hv⟩ := hY Y
    cases job with
    | none =>
      refine ⟨⟨⟨B,q,H,Y⟩,Refinement.identity _,⟨?_,good,fun _ => rfl,by simp⟩⟩⟩
      simpa using hv.some
    | some z =>
      obtain ⟨P,hP,hq⟩ := repair i x.1 x.2 ⟨B,q,H,Y⟩ good z (valid z rfl)
      exact ⟨⟨⟨B,q,H,Y⟩,P,⟨hq.some,good,by simp,fun v he => (Option.some.inj he) ▸ hP⟩⟩⟩)
  let V : Run p u hℓ := ⟨fun i => (T.state i).1,fun i => (T.action i).1,
    fun i => (T.action i).2.1,fun i => congrArg Sigma.fst (T.next_eq i)⟩
  exact ⟨V,fun i => (T.state i).2,T.job,congrArg Sigma.fst h₀,fun i => (T.action i).2.2.property.1,
    fun i => (T.action i).2.2.property.2.1,fun i => (T.action i).2.2.property.2.2,T.eligible_at,T.unique,T.fair⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
