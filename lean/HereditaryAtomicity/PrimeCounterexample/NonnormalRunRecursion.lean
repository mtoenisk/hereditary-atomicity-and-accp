import HereditaryAtomicity.PrimeCounterexample.InterleavedPureLog
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalFraction

/-! # Recursing through the complete nonnormal physical schedule -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p]
variable {i d : ℕ} {S T : PhysicalStage p C Ω}

variable {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}

/-- The output of each concrete ordinary equation still has a strictly
positive pole. Every intermediate raw inclusion preserves positivity,
including all firings which follow that equation. -/
theorem ChronologicalRound.positive (s : ChronologicalRound i S T H H')
    (hz : 0<S.rawLog (algebraMap (ZMod p)[X] S.raw X)) (he : 0<S.rawLog (H.e (Fin.last i))) :
    0<T.rawLog (algebraMap (ZMod p)[X] T.raw X) ∧ 0<T.rawLog (H'.e (Fin.last (i+1))) := by
  let f := s.path.extension
  have seedPure := s.pure.pos_liftRaw _ hz
  rw [AlgHom.commutes] at seedPure
  have seedOrd := s.ordinaryInclusion.pos_liftRaw _ seedPure
  rw [AlgHom.commutes] at seedOrd
  have seedT := f.pos_liftRaw _ seedOrd
  rw [AlgHom.commutes] at seedT
  have head := s.pure.pos_liftRaw _ he
  have hx : 0<s.ordinary.rawLog s.x := by
    change 0<(s.ordinary.boundary (Subfield.inclusion s.ordinary.fields.contains (s.x:s.ordinary.fields.arithmetic))).log
    rw [s.endpoint_pole _ rfl]
    exact mul_pos (by exact_mod_cast (Nat.zero_le _).trans_lt s.protectedChoice.choice.degree_lt) head
  refine ⟨seedT,?_⟩
  rw [s.retained]
  change 0<T.rawLog (PhysicalStage.liftRaw f.raw (Fin.snoc (α := fun _ : Fin (i+2) => s.ordinary.raw) _ s.x (Fin.last _)))
  rw [Fin.snoc_last]
  exact f.pos_liftRaw _ hx

theorem ChronologicalRound.order_le (s : ChronologicalRound i S T H H') : S.order≤T.order :=
  s.pure.inclusion.trans (s.ordinaryInclusion.raw.trans s.path.extension.raw)

theorem ChronologicalRound.includes_root_field (s : ChronologicalRound i S T H H') :
    (geometricRootField p S.fields.arithmetic (i+1)).toSubfield≤T.fields.arithmetic.toSubfield :=
  s.pure.arithmetic ▸ s.ordinaryInclusion.arithmetic.trans s.path.extension.arithmetic

/-- The inductive state only requires positivity for the seed and latest
endpoint. The pole budget, sheet valuations and residue tests remain in
the record of the actual move at each index. -/
structure PositiveHistory (i : ℕ) where
  stage : PhysicalStage p C Ω
  history : PhysicalHistory stage i
  seed : 0<stage.rawLog (algebraMap (ZMod p)[X] stage.raw X)
  endpoint : 0<stage.rawLog (history.e (Fin.last i))

variable [PerfectRing Ω p]

/-- Consecutive chosen physical rounds determine a directed affine union in which every stage function acquires a Frobenius root. -/
theorem exists_infinite_physical_run_of_rounds (seed : PhysicalStage p C Ω)
    (hz : 0<seed.rawLog (algebraMap (ZMod p)[X] seed.raw X))
    (ordinaryCut fireCut : ℕ → PhysicalStage p C Ω → ℕ)
    (next : ∀ (i : ℕ) (S : PhysicalStage p C Ω) (H : PhysicalHistory S i),
      0<S.rawLog (algebraMap (ZMod p)[X] S.raw X) → 0<S.rawLog (H.e (Fin.last i)) →
      ∃ (T : PhysicalStage p C Ω) (J : PhysicalHistory T (i+1)), ∃ s : ChronologicalRound i S T H J,
        ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i) :
    ∃ H : ∀ i,PositiveHistory (p := p) (C := C) (Ω := Ω) i,
      (H 0).stage=seed ∧ (∀ i,∃ s : ChronologicalRound i (H i).stage (H (i+1)).stage (H i).history (H (i+1)).history,
        ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i) ∧
      ∃ A : ℕ →o Subalgebra (ZMod p)[X] Ω, (∀ i,A i=(H i).stage.order) ∧
        (∀ i,Module.Finite (ZMod p)[X] (A i)) ∧
        (∀ i (a : A i), ∃ j,∃ b ∈ Subfield.closure (A j : Set Ω),b^p=a) := by
  let initial : PositiveHistory (p := p) (C := C) (Ω := Ω) 0 := ⟨seed,.start seed,hz,hz⟩
  have choose (i) (h : PositiveHistory (p := p) (C := C) (Ω := Ω) i) :
      ∃ t : PositiveHistory (p := p) (C := C) (Ω := Ω) (i+1),
        ∃ s : ChronologicalRound i h.stage t.stage h.history t.history,
          ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i := by
    obtain ⟨T,J,s,late,cut⟩ := next i h.stage h.history h.seed h.endpoint
    obtain ⟨hz',hx⟩ := s.positive h.seed h.endpoint
    exact ⟨⟨T,J,hz',hx⟩,s,late,cut⟩
  let H : ∀ i, PositiveHistory (p := p) (C := C) (Ω := Ω) i :=
    Nat.rec initial (fun i h => (choose i h).choose)
  have cert (i) : ∃ s : ChronologicalRound i (H i).stage (H (i+1)).stage (H i).history (H (i+1)).history,
      ordinaryCut i s.before≤s.protectedChoice.round ∧ s.cutoff=fireCut i :=
    (choose i (H i)).choose_spec
  let J (i) := (cert i).choose
  let M (i) := (H i).stage
  have mono (i) : (M i).order≤(M (i+1)).order := (J i).order_le
  let A : ℕ →o Subalgebra (ZMod p)[X] Ω := ⟨fun i => (M i).order,monotone_nat_of_le_succ mono⟩
  exact ⟨H,rfl,cert,A,fun _ => rfl,fun i => (M i).order_finite,
    stage_pth_roots_of_physical_rounds M mono (fun i => (J i).includes_root_field)⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
