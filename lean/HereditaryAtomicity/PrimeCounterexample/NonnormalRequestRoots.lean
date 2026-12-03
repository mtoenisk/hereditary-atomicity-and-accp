import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory

/-! # Frobenius depth available to every request in a physical round -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra C[X] Ω] [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower C[X] (RatFunc C) Ω] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [CharP Ω p]

theorem RawRequest.terminal_depth_le {i : ℕ} (r : RawRequest i) :
    padicValNat p (r.exponent i)+1 ≤ i+1 := by
  have hr : r.rootPower p≤r.exponent i := Nat.le_of_dvd r.terminal_pos (r.rootPower_dvd_terminal p)
  have he : r.exponent i < i+1 := by
    rw [RawRequest.exponent,dite_eq_left (Nat.lt_succ_self _)]
    exact Fin.isLt _
  exact Nat.succ_le_succ (((Nat.lt_pow_self hp.out.one_lt).le.trans hr).trans (Nat.le_of_lt_succ he))

variable {S T : PhysicalStage p C Ω} {i : ℕ} {P : PhysicalHistory S i} {Q : PhysicalHistory T (i+1)}

/-- At the postordinary normalized stage every earlier function admits the full
root required in the request, including one more Frobenius than the terminal
multiplicity. The raw order only contains its weighted generating coordinate. -/
theorem ChronologicalRound.request_old_root [PerfectRing Ω p] (s : ChronologicalRound i S T P Q)
    (r : RawRequest i) (a : S.raw) :
    ∃ b : integralClosure (ZMod p)[X] s.ordinary.fields.arithmetic,
      ((b:s.ordinary.fields.arithmetic):Ω)^(p*r.rootPower p)=S.value a := by
  let d := padicValNat p (r.exponent i)
  have hr : p^(d+1)=p*r.rootPower p := pow_succ' ..
  obtain ⟨c,hc⟩ := s.pure.normalized_roots a (d+1) r.terminal_depth_le
  let b : s.ordinary.fields.arithmetic := ⟨((c:s.before.fields.arithmetic):Ω),
    s.ordinaryInclusion.arithmetic (c:s.before.fields.arithmetic).property⟩
  let m := IsScalarTower.toAlgHom (ZMod p)[X] s.ordinary.fields.arithmetic Ω
  have hi : IsIntegral (ZMod p)[X] b := (isIntegral_algHom_iff m Subtype.val_injective).mp
    (c.property.map (IsScalarTower.toAlgHom (ZMod p)[X] s.before.fields.arithmetic Ω))
  exact ⟨⟨b,hi⟩,hr ▸ hc⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
