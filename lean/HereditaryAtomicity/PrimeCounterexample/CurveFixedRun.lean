import HereditaryAtomicity.PrimeCounterexample.CurveGeometricBudget
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedRound
import HereditaryAtomicity.PrimeCounterexample.CurveInitialData

/-! # The prime-field run from the seed and both geometric successors -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

variable (p : ℕ) [Fact p.Prime]

local instance (S : FixedStage p) : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance (S : FixedStage p) : Algebra (ZMod p) S.ring := ZMod.algebra _ _
attribute [local instance] finiteType_of_stage

/-- The coefficient estimate on finite fields supplies the estimate for every closed fibre. -/
theorem closedPointEstimate_of_field_estimate
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k)
    {A : Type} [CommRing A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    (q : Ideal A) (hq : q.IsMaximal) : ClosedPointHsuEstimate p q hq := by
  let := hq
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Module.Finite (ZMod p) (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let : Finite (A ⧸ q) := Module.finite_of_finite (ZMod p)
  let : Fintype (A ⧸ q) := Fintype.ofFinite _
  let : CharP (A ⧸ q) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (A ⧸ q)).injective p
  exact hsu (A ⧸ q)

/-- Use the actual seed and the ordinary arithmetic construction with any
balanced certificate supplied at a request. Its complete numerical budget
and strict endpoint chain hold in the same fair run. -/
theorem exists_seeded_geometric_run
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k)
    (bal : ℕ → GeometricStage p → GeometricStage p → CommonField p → Prop)
    (hb : ∀ i (s : GeometricStage p) (a : s.1.Request), ∃ t : GeometricStage p,
      s.1.Split t.1 (a.val : CommonField p) ∧ bal i s t (a.val : CommonField p)) :
    ∃ T : Run (fun s : GeometricStage p => s.1), T.stage 0 = ⟨seedStage p, initialData p⟩ ∧
      T.prepared 0 = ⟨seedStage p, initialData p⟩ ∧
      (∀ i, Nonempty (OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))) ∧
      (∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
        bal i (T.stage i) (T.prepared i) w) ∧
      (∀ i, 7 < T.poleLength.degree (T.endpoint i) ∧ T.poleLength.degree (T.endpoint i) ≤ 8 ∧
        0 < T.poleLength.degree (T.ratio i) ∧ T.poleLength.degree (T.ratio i) < 1 / (2 : ℝ)^(i+1)) ∧
      StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain := by
  obtain ⟨T,hseed,hprep,hO,hB⟩ := exists_geometric_run p ⟨seedStage p, initialData p⟩
    (fun _ q hq => closedPointEstimate_of_field_estimate p hsu q hq) bal hb
  let O i := (hO i).some
  have h₀ := congrArg Sigma.fst hseed
  exact ⟨T,hseed,hprep,hO,hB,T.geometric_budget h₀ O,T.geometric_strict_chain h₀ O⟩

/-- A fair run in the common separable closure, with every chosen ordinary
and balanced model. The balanced auxiliary prime may be chosen after any
specified request-dependent lower bound. The only arithmetic hypothesis is
the finite-field coefficient estimate in characteristic p. -/
theorem exists_fixed_field_run
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k)
    (cutoff : ℕ → (s : GeometricStage p) → s.1.Request → ℕ) :
    ∃ T : Run (fun s : GeometricStage p => s.1), T.stage 0 = ⟨seedStage p, initialData p⟩ ∧
      T.prepared 0 = ⟨seedStage p, initialData p⟩ ∧
      (∀ i, Nonempty (OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))) ∧
      (∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
        ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        ∃ M : BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a, cutoff i (T.stage i) a ≤ M.auxPrime) ∧
      (∀ i, 7 < T.poleLength.degree (T.endpoint i) ∧ T.poleLength.degree (T.endpoint i) ≤ 8 ∧
        0 < T.poleLength.degree (T.ratio i) ∧ T.poleLength.degree (T.ratio i) < 1 / (2 : ℝ)^(i+1)) ∧
      StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain := by
  classical
  let bal (i : ℕ) (s t : GeometricStage p) (w : CommonField p) : Prop :=
    ∃ a : s.1.Request, (a.val : CommonField p) = w ∧
      ∃ M : BalancedRoundModel p s.1 t.1 a, cutoff i s a ≤ M.auxPrime
  have hb (i : ℕ) (s : GeometricStage p) (a : s.1.Request) :
      ∃ t : GeometricStage p, s.1.Split t.1 (a.val : CommonField p) ∧ bal i s t (a.val : CommonField p) := by
    obtain ⟨T,⟨J⟩,hSplit,M,hM⟩ := s.2.exists_balanced_round_after s.1 a (cutoff i s a)
    exact ⟨⟨T,J⟩,hSplit,a,rfl,M,hM⟩
  exact exists_seeded_geometric_run p hsu bal hb

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
