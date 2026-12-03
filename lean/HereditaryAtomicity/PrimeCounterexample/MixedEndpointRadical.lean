import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun

/-! # Each active endpoint divides the original endpoint in its own arithmetic stage -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}

namespace Run
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

/-- This divisibility lives in the current arithmetic ring, including any
balanced repair performed after the preceding ordinary equation. -/
theorem endpoint_dvd_initial (i : ℕ) :
    (V.state i).endpoint ∣ Subring.inclusion (V.increasing (Nat.zero_le i)) (V.state 0).endpoint := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    let R := V.round i
    let P := V.post i
    let m : (V.state i).A →+* (V.state (i+1)).A := Subring.inclusion (V.increasing (Nat.le_succ i))
    let y : (V.state (i+1)).A := ⟨(R.chosen.y : U),by
      rw [V.next_eq i]
      exact P.inc R.chosen.y.property⟩
    refine ⟨y*m z,Subtype.ext ?_⟩
    have he : ((V.state (i+1)).endpoint : U) = (R.chosen.x : U) := by
      rw [V.next_eq i]
      rfl
    change ((V.state 0).endpoint : U) = ((V.state (i+1)).endpoint : U)*((R.chosen.y : U)*(z : U))
    rw [he,← mul_assoc,R.chosen.split]
    exact congrArg Subtype.val hz

/-- Protecting the initial principal divisor suffices for radicality of
the moving arithmetic endpoint at every future round. -/
theorem endpoint_radical_of_initial (i : ℕ)
    (h : IsRadical (Subring.inclusion (V.increasing (Nat.zero_le i)) (V.state 0).endpoint)) :
    IsRadical (V.state i).endpoint :=
  h.of_dvd (fun eq => (V.state 0).nonzero (congrArg Subtype.val eq)) (V.endpoint_dvd_initial i)

end Run
end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
