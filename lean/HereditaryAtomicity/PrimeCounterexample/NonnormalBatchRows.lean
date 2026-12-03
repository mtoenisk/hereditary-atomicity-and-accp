import HereditaryAtomicity.PrimeCounterexample.NonnormalPreparedData

/-! # The physical rows and stages in a finite firing list -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

/-- A single physically performed cover, retaining its degree, old-field
contraction, strict size gap, both generated fields and unpowered row.
The pair of indices of a request belongs to the ordinary round. -/
structure ServedAt {i : ℕ} (r : RawRequest i) (endpoint block : Ω) (cut : ℕ)
    (S T : PhysicalStage p C Ω) where
  extension : BatchExtension S T
  root : Ω
  degree : ℕ
  prime_degree : degree.Prime
  degree_gt : cut<degree
  arithmetic : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮root⟯.toSubfield
  geometric : T.fields.geometric.toSubfield=S.fields.geometric⟮root⟯.toSubfield
  arithmetic_sep : Algebra.IsSeparable S.fields.arithmetic S.fields.arithmetic⟮root⟯
  geometric_sep : Algebra.IsSeparable S.fields.geometric S.fields.geometric⟮root⟯
  scale : T.scale=S.scale/degree
  val : ∀ (a : S.fields.geometric) (b : T.fields.geometric),(a:Ω)=(b:Ω) →
    T.boundary b=(S.boundary a)^degree
  contraction : ∀ b : S.fields.arithmetic,(b:Ω) ∈ T.order ↔ b ∈ S.raw
  small : ∀ b : T.raw, T.scale*(T.boundary (Subfield.inclusion T.fields.contains b)).log≤1 →
    ((b:T.fields.arithmetic):Ω) ∈ S.order
  row : ChosenRootRow p T.order.toSubring endpoint block r
  preparation : PreparedFiring S r
  firstCoordinate : row.X=root
  otherCoordinate : row.Y ∈ T.fields.arithmetic
  endpointParameter : row.T=(preparation.t:Ω)
  blockParameter : row.g=(preparation.g:Ω)
  residuePeriod : row.s=preparation.s
  rowDegree : row.m+row.n=degree
  m_pos : 0<row.m
  arithmeticDegree : Module.finrank S.fields.arithmetic S.fields.arithmetic⟮root⟯=degree
  geometricDegree : Module.finrank S.fields.geometric S.fields.geometric⟮root⟯=degree

variable (base : PhysicalStage p C Ω) {i : ℕ} (e h : RawRequest i → base.raw)

/-- Only requests with these prescribed endpoint and block are prepared.
Their translations, root powers and strict pole tests are part of the data. -/
abbrev Eligible (r : RawRequest i) := { a : PreparedFiring base r // a.endpoint=e r ∧ a.block=h r }

variable (cut : PhysicalStage p C Ω → ℕ)

/-- Actual intermediate stages matter for switching a sheet at one
inserted cover and keeping the remaining choices active. -/
inductive BatchPath : PhysicalStage p C Ω → PhysicalStage p C Ω → List (RawRequest i) → Type _
  | nil (S) : BatchPath S S []
  | idle {S T r tail} (no : ¬Nonempty (Eligible base e h r)) (rest : BatchPath S T tail) :
      BatchPath S T (r::tail)
  | fire {S M T r tail} (step : ServedAt r ((e r:base.fields.arithmetic):Ω) ((h r:base.fields.arithmetic):Ω)
      (cut S) S M) (rest : BatchPath M T tail) : BatchPath S T (r::tail)

attribute [local instance] Polynomial.algebra

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
