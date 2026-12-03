import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryRound
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalHistory

/-! # The chronological pure, ordinary and inserted steps -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]

/-- Fraction membership and raw membership are recorded separately at a
pure step, since its entire root field and its weighted order play
different roles. -/
structure FullPureStep (S T : PhysicalStage p C Ω) [CharP Ω p] (d : ℕ) where
  w : S.raw
  b : S.raw
  u : Ω
  power : u^(p^d)=((w:S.fields.arithmetic):Ω)
  oldJets : ∀ (M : Ideal S.raw) [M.IsMaximal],algebraMap (ZMod p)[X] S.raw X ∈ M →
    Prime (algebraMap S.raw (Localization.AtPrime M) w) ∧ IsUnit (algebraMap S.raw (Localization.AtPrime M) b)
  arithmetic : T.fields.arithmetic.toSubfield=(geometricRootField p S.fields.arithmetic d).toSubfield
  geometric : T.fields.geometric.toSubfield=(geometricRootField p S.fields.geometric d).toSubfield
  arithmetic_chosen : T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield
  geometric_chosen : T.fields.geometric.toSubfield=S.fields.geometric⟮u⟯.toSubfield
  arithmetic_degree : Module.finrank S.fields.arithmetic S.fields.arithmetic⟮u⟯=p^d
  geometric_degree : Module.finrank S.fields.geometric S.fields.geometric⟮u⟯=p^d
  scale : T.scale=S.scale/(p^d:ℕ)
  inclusion : S.order≤T.order
  coordinate : ((b:S.fields.arithmetic):Ω)*u ∈ T.order
  order_eq : T.order.toSubring=(Algebra.adjoin S.order.toSubring {((b:S.fields.arithmetic):Ω)*u}).toSubring
  contraction : ∀ a : S.fields.arithmetic,(a:Ω) ∈ T.order ↔ a ∈ S.raw
  ramification : ∀ (a : S.fields.geometric) (c : T.fields.geometric),(a:Ω)=(c:Ω) →
    T.boundary c=(S.boundary a)^(p^d)
  small : ∀ a : T.raw, T.scale*(T.boundary (Subfield.inclusion T.fields.contains (a:T.fields.arithmetic))).log≤1 →
    ((a:T.fields.arithmetic):Ω) ∈ S.order

variable {S P : PhysicalStage p C Ω} {d : ℕ} [CharP Ω p]

/-- Every earlier affine element has its desired perfect-field power
root in the new arithmetic normalization, and the root is integral
over the very same original polynomial seed. -/
theorem FullPureStep.normalized_roots [PerfectRing Ω p] (step : FullPureStep S P d)
    (a : S.raw) (c : ℕ) (hc : c≤d) :
    ∃ b : integralClosure (ZMod p)[X] P.fields.arithmetic,((b:P.fields.arithmetic):Ω)^(p^c)=((a:S.fields.arithmetic):Ω) := by
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  obtain ⟨b,hb⟩ := (iterateFrobeniusEquiv Ω p c).surjective ((a:S.fields.arithmetic):Ω)
  change b^(p^c)=((a:S.fields.arithmetic):Ω) at hb
  have hf : b ∈ P.fields.arithmetic.toSubfield := by
    rw [step.arithmetic]
    change b^(p^d) ∈ S.fields.arithmetic
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [pow_add,pow_mul,hb]
    exact S.fields.arithmetic.toSubalgebra.pow_mem (a:S.fields.arithmetic).property (p^l)
  have hi : IsIntegral (ZMod p)[X] b := (show IsIntegral (ZMod p)[X] (b^(p^c)) from hb ▸
    (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom (ZMod p)[X] S.raw Ω)).of_pow (pow_pos (Fact.out : p.Prime).pos c)
  let x : P.fields.arithmetic := ⟨b,hf⟩
  exact ⟨⟨x,(isIntegral_algHom_iff (IsScalarTower.toAlgHom (ZMod p)[X] P.fields.arithmetic Ω) Subtype.val_injective).mp hi⟩,hb⟩

private local instance chartSeedConstants (S : PhysicalStage p C Ω) :
    Algebra (ZMod p) (integralClosure (ZMod p)[X] S.fields.arithmetic) :=
  ((algebraMap (ZMod p)[X] _).comp (algebraMap (ZMod p) (ZMod p)[X])).toAlgebra

/-- The signed chart on the actual arithmetic normalization, independent
of the choice of algebra instances on the raw order. -/
structure NormalizedOrdinaryChart (S : PhysicalStage p C Ω) (e : S.raw) (F : S.raw[X])
    (x y : Ω) (m n : ℕ) where
  old : integralClosure (ZMod p)[X] S.fields.arithmetic
  polynomial : (integralClosure (ZMod p)[X] S.fields.arithmetic)[X]
  old_value : ((old:S.fields.arithmetic):Ω)=((e:S.fields.arithmetic):Ω)
  polynomial_value : polynomial.map (algebraMap (integralClosure (ZMod p)[X] S.fields.arithmetic) Ω)=F.map (algebraMap S.raw Ω)
  separating : integralClosure (ZMod p)[X] S.fields.arithmetic
  old_power : ∃ t : integralClosure (ZMod p)[X] S.fields.arithmetic,old=t^p
  correction : ∃ G, polynomial=G+Polynomial.C separating*X ∧ ∀ j,∃ a : integralClosure (ZMod p)[X] S.fields.arithmetic,G.coeff j=a^p
  pure_slot : ∀ β : integralClosure (ZMod p)[X] S.fields.arithmetic →ₐ[(ZMod p)] AlgebraicClosure (ZMod p),
    β (algebraMap (ZMod p)[X] _ X)=0 → ¬OrdinaryPresentation.CriticalAt β separating
  smooth : Algebra.Smooth (ZMod p) (OrdinaryPresentation.Ring old 0 polynomial m n)
  degree : polynomial.natDegree<n
  constant : polynomial.coeff 0=1
  ring : Subalgebra (integralClosure (ZMod p)[X] S.fields.arithmetic) S.fields.arithmetic⟮y⟯
  normalized : ring.restrictScalars (ZMod p)[X]=integralClosure (ZMod p)[X] S.fields.arithmetic⟮y⟯
  signed : OrdinaryPresentation.Ring old 0 polynomial m n ≃ₐ[integralClosure (ZMod p)[X] S.fields.arithmetic] ring
  endpoint : ((signed (OrdinaryPresentation.endpoint old 0 polynomial m n):S.fields.arithmetic⟮y⟯):Ω)=x
  ratio : ((signed (OrdinaryPresentation.ratio old 0 polynomial m n):S.fields.arithmetic⟮y⟯):Ω)=y

variable [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω]

/-- A complete round keeps the exact junctures in the order proof: the
pure stage, the ordinary signed stage, and the entire enumerated list
before the next round. Its history is indexed by actual endpoints. -/
structure ChronologicalRound (i : ℕ) (S T : PhysicalStage p C Ω) (old : PhysicalHistory S i)
    (next : PhysicalHistory T (i+1)) where
  before : PhysicalStage p C Ω
  ordinary : PhysicalStage p C Ω
  pure : FullPureStep S before (i+1)
  ordinaryInclusion : BatchExtension before ordinary
  x : ordinary.raw
  y : ordinary.raw
  points : Finset (Ideal before.raw)
  constants : Subfield (AlgebraicClosure (ZMod p))
  [finite : Fintype constants]
  protectedChoice : InterleavedBlockReturn.Round p (algebraMap before.raw Ω) (algebraMap (ZMod p)[X] before.raw X)
    ((old.map pure.inclusion).e (Fin.last i)) ((x:ordinary.fields.arithmetic):Ω) ((y:ordinary.fields.arithmetic):Ω)
    (Function.Embedding.subtype (· ∈ points)) constants i
  late : i+1≤protectedChoice.round
  comparison_valuation : letI := before.fractionRaw
    protectedChoice.v=(before.boundary.comap (Subfield.inclusion before.fields.contains)).comap
      (FractionRing.algEquiv before.raw before.fields.arithmetic).toRingHom
  lower_degree : protectedChoice.lower.natDegree<protectedChoice.choice.n
  side : OrdinaryInfinity.CoefficientSide (before.boundary.comap (Subfield.inclusion before.fields.contains))
    (((old.map pure.inclusion).e (Fin.last i)):before.fields.arithmetic) 0
    (protectedChoice.lower.map (algebraMap before.raw before.fields.arithmetic)) protectedChoice.choice.m protectedChoice.choice.n
  arithmetic_field : ordinary.fields.arithmetic.toSubfield=before.fields.arithmetic⟮((y:ordinary.fields.arithmetic):Ω)⟯.toSubfield
  geometric_field : ordinary.fields.geometric.toSubfield=before.fields.geometric⟮((y:ordinary.fields.arithmetic):Ω)⟯.toSubfield
  arithmetic_degree : Module.finrank before.fields.arithmetic before.fields.arithmetic⟮((y:ordinary.fields.arithmetic):Ω)⟯=
    protectedChoice.choice.m+protectedChoice.choice.n
  geometric_degree : Module.finrank before.fields.geometric before.fields.geometric⟮((y:ordinary.fields.arithmetic):Ω)⟯=
    protectedChoice.choice.m+protectedChoice.choice.n
  arithmetic_separable : Algebra.IsSeparable before.fields.arithmetic before.fields.arithmetic⟮((y:ordinary.fields.arithmetic):Ω)⟯
  geometric_separable : Algebra.IsSeparable before.fields.geometric before.fields.geometric⟮((y:ordinary.fields.arithmetic):Ω)⟯
  raw_chart : let a := (old.map pure.inclusion).e (Fin.last i)
    let m := protectedChoice.choice.m
    let n := protectedChoice.choice.n
    let F := protectedChoice.lower
    ∃ f : OrdinaryPresentation.Ring a 0 F m n →ₐ[before.raw] Ω, Function.Injective f ∧
      f (OrdinaryPresentation.endpoint a 0 F m n)=((x:ordinary.fields.arithmetic):Ω) ∧
      f (OrdinaryPresentation.ratio a 0 F m n)=((y:ordinary.fields.arithmetic):Ω) ∧ ∀ t : Ω,t∈ordinary.order ↔ t∈f.range
  chart : NormalizedOrdinaryChart before ((old.map pure.inclusion).e (Fin.last i)) protectedChoice.lower
    ((x:ordinary.fields.arithmetic):Ω) ((y:ordinary.fields.arithmetic):Ω) protectedChoice.choice.m protectedChoice.choice.n
  product : (((old.map pure.inclusion).map ordinaryInclusion.raw).e (Fin.last i))=x*y
  cutoff : PhysicalStage p C Ω → ℕ
  path : let H := ((old.map pure.inclusion).map ordinaryInclusion.raw).append x y product
    BatchPath ordinary H.requestEndpoint H.requestBlock cutoff ordinary T (finiteRequests i).toList
  retained : let H := ((old.map pure.inclusion).map ordinaryInclusion.raw).append x y product
    next=H.map path.extension.raw
  ratio_pole : ∀ b : ordinary.fields.geometric,(b:Ω)=((y:ordinary.fields.arithmetic):Ω) →
    (ordinary.boundary b).log=protectedChoice.choice.m*(before.boundary
      (Subfield.inclusion before.fields.contains (((old.map pure.inclusion).e (Fin.last i)):before.fields.arithmetic))).log
  endpoint_pole : ∀ b : ordinary.fields.geometric,(b:Ω)=((x:ordinary.fields.arithmetic):Ω) →
    (ordinary.boundary b).log=protectedChoice.choice.n*(before.boundary
      (Subfield.inclusion before.fields.contains (((old.map pure.inclusion).e (Fin.last i)):before.fields.arithmetic))).log
  scale : ordinary.scale=before.scale/(protectedChoice.choice.m+protectedChoice.choice.n:ℕ)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
