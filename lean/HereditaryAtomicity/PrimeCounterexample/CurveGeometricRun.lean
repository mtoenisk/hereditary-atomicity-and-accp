import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryIteration
import HereditaryAtomicity.PrimeCounterexample.CurveTwistRound

/-! # The actual protected ordinary covers in the fair geometric tower -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation
open scoped WithZero

variable (p : ℕ) [Fact p.Prime]

/-- A state of the fair recursion is a ring in the fixed field together
with its point at infinity and its simple endpoint zero. -/
abbrev GeometricStage := Σ S : FixedStage p, StageData p S

local instance (S : FixedStage p) : FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S
local instance (S : FixedStage p) : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance (S : FixedStage p) : Algebra (ZMod p) S.ring := ZMod.algebra _ _
attribute [local instance] finiteType_of_stage

set_option maxHeartbeats 1600000 in
/-- The protected list, twist field, interpolated coefficients and actual
ring isomorphism selected at one ordinary round of the recursion. -/
structure OrdinaryRound (r : ℕ) (s t : GeometricStage p) where
  «protected» : Finset (Ideal s.1.ring)
  maximal : ∀ q ∈ «protected», q.IsMaximal
  critical : ∀ q : Ideal s.1.ring, q.IsMaximal →
    s.1.endpoint ∈ q ∨ CriticalAtIdeal (ZMod p) q s.1.endpoint → q ∈ «protected»
  bounded : ∀ q ∈ CurveSeed.pointsOverDegreeLE p s.1.ring r, q ∈ «protected»
  field : Subfield (AlgebraicClosure (ZMod p))
  finiteField : Fintype field
  fieldValues : ∀ j : «protected», ∀ f : s.1.ring →+* AlgebraicClosure (ZMod p),
    RingHom.ker f = j.val → ∀ a, f a ∈ field
  equation : @CurveEquation p _ s.1.ring (FractionRing s.1.ring) «protected» _ _ _ _
    s.1.endpoint (s.2.infinity.point.valuation _) (Function.Embedding.subtype fun q => q ∈ «protected»)
    (@boundedPowerTwists field (AlgebraicClosure (ZMod p)) _ finiteField _ _ r) r
  ordinary : s.1.Ordinary t.1
  endpointPole : t.2.pole t.1.endpoint = equation.n * s.2.pole s.1.endpoint
  ratioPole : t.2.pole t.1.ratio = equation.m * s.2.pole s.1.endpoint
  model : equation.affine ≃ₐ[CurveSeed.Ring p] t.1.ring
  endpoint_eq : model (endpoint s.1.endpoint 0 equation.lower equation.m equation.n) = t.1.endpoint
  ratio_eq : model (ratio s.1.endpoint 0 equation.lower equation.m equation.n) = t.1.ratio
  fixes : ∀ a : s.1.ring, (model (algebraMap s.1.ring equation.affine a) : CommonField p) = a

attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 700000 in
/-- Every prepared stage admits the complete protected ordinary transition. -/
theorem exists_ordinary_transition (r : ℕ) (s : GeometricStage p)
    (hsu : ∀ (q : Ideal s.1.ring) (hq : q.IsMaximal), ClosedPointHsuEstimate p q hq) :
    ∃ t : GeometricStage p, Nonempty (OrdinaryRound p r s t) := by
  let := s.2.smooth
  obtain ⟨Z,hZ,hcover,hbounded,K,hK,hvalues,Q,T,hST,f,hx,hy,hbase,hr,hs⟩ :=
    exists_ordinary_round_with_twist_field s.1 (s.2.infinity.point.valuation _) s.2.positive
      (differential_ne_zero_of_noncritical s.2.zero _ s.2.noncritical) s.2.radical s.2.zero.toRingHom
      s.2.vanishes hsu r
  obtain ⟨J,hJx,hJy⟩ := Q.stageData_of_model s.1 T s.2 (fun i => hZ i i.property)
    (fun q hq h => ⟨⟨q,hcover q hq (.inl h)⟩,rfl⟩) hST f hx hy hbase hr hs
  exact ⟨⟨T,J⟩,⟨⟨Z,hZ,hcover,hbounded,K,hK,hvalues,Q,hST,hJx,hJy,f,hx,hy,hbase⟩⟩⟩

/-- Fair iteration retains every chosen ordinary transition and any specified
extra balanced properties. Balanced properties may refer to the actual input
and output states, the request and the round number. -/
theorem exists_geometric_run (seed : GeometricStage p)
    (hsu : ∀ (s : GeometricStage p) (q : Ideal s.1.ring) (hq : q.IsMaximal),
      ClosedPointHsuEstimate p q hq)
    (balanced : ℕ → GeometricStage p → GeometricStage p → CommonField p → Prop)
    (hb : ∀ n (s : GeometricStage p) (f : s.1.Request), ∃ t : GeometricStage p,
      s.1.Split t.1 (f.val : CommonField p) ∧ balanced n s t (f.val : CommonField p)) :
    ∃ T : Run (fun s : GeometricStage p => s.1), T.stage 0 = seed ∧ T.prepared 0 = seed ∧
      (∀ n, Nonempty (OrdinaryRound p (n+1) (T.prepared n) (T.stage (n+1)))) ∧
      ∀ n w, job (fun s : GeometricStage p => s.1) n (fun i => T.stage i) = some w →
        balanced n (T.stage n) (T.prepared n) w := by
  classical
  choose ordinary ho using fun n (s : GeometricStage p) => exists_ordinary_transition p (n+1) s (hsu s)
  choose repair hsplit hbal using hb
  obtain ⟨T,h0,hp0,hord,hserve⟩ := exists_run (fun s : GeometricStage p => s.1) seed ordinary repair
    (fun n s => (ho n s).some.ordinary) hsplit
  refine ⟨T,h0,hp0,fun n => hord n ▸ ho n (T.prepared n),?_⟩
  intro n w hw
  obtain ⟨f,hf,hprep⟩ := hserve n w hw
  rw [hprep, ← hf]
  exact hbal n (T.stage n) f

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
