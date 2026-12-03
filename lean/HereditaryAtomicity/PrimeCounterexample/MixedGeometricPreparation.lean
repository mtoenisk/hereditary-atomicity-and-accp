import HereditaryAtomicity.PrimeCounterexample.MixedGeometricData
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection
import HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection

/-! # Preparing the actual geometric ordinary step

The moving polynomial projection, tags and transverse form below are those
of the completed arithmetic state, embedded in its geometric image. Its
smoothness equation and both exponents are chosen before any new constant.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped Polynomial WithZero Classical MixedPrimeAlgebra
open MixedRoundPreparation IsDedekindDomain
open MixedOrdinarySuccessor

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {i d : ℕ} (Z : State p S i) (u : Fin d → S)

local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A

variable {V K : Type*} [Field K] [Algebra (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]

/-- The normality certificate refers to exactly the data fixed in this round. -/
def geometricReady (B : Prepared Z u) (v : HeightOneSpectrum V) : Prop :=
  let D := geometricData Z u B.T B.θ B.weights.N B.weights.m B.weights.n
  D.Admissible p ∧ D.Boundary (k := Ω) (K := K) v ∧ ∃ H : MixedIncidence.Parameters Ω,
    H ≠ 0 ∧ ∀ c, MvPolynomial.eval c H ≠ 0 → D.NormalStep (K := K) v c

variable {s : ℕ} (u' : Fin (s+1) → S)
variable [Algebra.FiniteType ℤ S] [IsFractionRing (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [CharP K p]
    [Algebra.FinitePresentation (ConstantClosure p) (MixedCommonImage.Stage (ConstantClosure p) Z.A)]

set_option maxHeartbeats 60000 in
/-- Given the previous geometric boundary and smoothness certificate, produce
the tagged and marked preparation with the common normal open in the actual
chosen ambient field. The fixed seed embedding supplies independence of the
moving projection automatically. -/
theorem prepare_geometric {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [Algebra R G] [Module.Finite R G] [Module.Flat R G]
    {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (request : Tags Z.A → Requests Z) (v : HeightOneSpectrum V)
    (hpole : 0 < (v.valuation K (algebraMap G K (geometricEndpoint Z))).log)
    (hold : ∀ q : PrimeSpectrum G, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω q.asIdeal)
    (fixed : MvPolynomial (Fin (s+1+1)) Ω →ₐ[Ω] G) (hinj : Function.Injective fixed)
    (hprojection : Module.Finite (Algebra.adjoin Ω
      (insert (geometricEndpoint Z) (Set.range (geometricRetained Z u')))) G) :
    ∃ B : Prepared Z u', B.request = request B.T ∧ B.J = baseLabels a ha Z B.request ∧
      geometricReady (K := K) Z u' B v := by
  let f := MixedMovingProjection.map (geometricEndpoint Z) (geometricRetained Z u')
  let := f.toRingHom.toAlgebra
  let : Module.Finite (MixedIncidence.Retained s Ω)[X] G :=
    MixedMovingProjection.map_finite _ _ hprojection
  let : FaithfulSMul (MixedIncidence.Retained s Ω)[X] G :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (MixedMovingProjection.map_injective _ _ fixed hinj hprojection)
  let : IsScalarTower Ω (MixedIncidence.Retained s Ω)[X] G :=
    IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let : Algebra.FiniteType ℤ Z.A := finiteType_of_inclusion Z.inc Z.finiteA
  obtain ⟨T⟩ := exists_tags Z.A
  obtain ⟨θ,hθ⟩ := fresh Z
  let req := request T
  let N := 8*(req.generatorBound+1)
  let D := geometricData Z u' T θ N 0 0
  let J := baseLabels a ha Z req
  have hNpos : 0 < D.N := by change 0 < 8*(req.generatorBound+1); omega
  have hgenN : 8 * req.generatorBound ≤ D.N := by change 8*_ ≤ 8*(req.generatorBound+1); omega
  have htags : Algebra.adjoin Ω (Set.range D.tag) = ⊤ := geometricTags_generate Z u' T θ N 0 0
  have he : f Polynomial.X = D.e := MixedMovingProjection.map_X (geometricEndpoint Z) (geometricRetained Z u')
  have hb := MixedMovingProjection.map_C_transverse (geometricEndpoint Z) (geometricRetained Z u') (θ : Ω)
  let := (inferInstance : Algebra.HasGoingDown (MixedIncidence.Retained s Ω)[X] G)
  obtain ⟨W,hN,good⟩ := D.exists_protected_normal_open (S := R) (p := p) v
    hNpos (show Function.Injective D.slot from Subtype.val_injective)
    (fun j => Nat.zero_lt_of_lt (T.positive j j.property))
    hpole (Data.valuation_constants_le_one (ZMod p)
      ((algebraMap G K).comp (algebraMap Ω G)) (v.valuation K))
    s hold (θ : Ω) htags he hb i req.generatorBound T.height req.endpointPole
      (coordDegree Z T J) (priorPeak Z) req.extraDegree hgenN
  refine ⟨⟨req,T,J,θ,hθ,W⟩,rfl,rfl,?_⟩
  have heq : geometricData Z u' T θ W.N W.m W.n = D.withExponents W.m W.n := by
    rw [hN]
    rfl
  change (geometricData Z u' T θ W.N W.m W.n).Admissible p ∧
    (geometricData Z u' T θ W.N W.m W.n).Boundary (k := Ω) (K := K) v ∧
      ∃ H : MixedIncidence.Parameters Ω, H ≠ 0 ∧ ∀ c, MvPolynomial.eval c H ≠ 0 →
        (geometricData Z u' T θ W.N W.m W.n).NormalStep (K := K) v c
  rw [heq]
  exact good

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
