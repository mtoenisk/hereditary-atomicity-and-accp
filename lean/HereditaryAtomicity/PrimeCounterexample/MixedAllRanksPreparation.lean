import HereditaryAtomicity.PrimeCounterexample.MixedZeroTransversePreparation
import Mathlib.RingTheory.Algebraic.MvPolynomial

/-! # Ordinary mixed preparation with any number of retained coordinates -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open IsDedekindDomain MixedRoundPreparation
open scoped WithZero MixedPrimeAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {i d : ℕ} (Z : State p S i) (u : Fin d → S)

local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A

variable {V K : Type*} [Field K]
  [Algebra (MixedCommonImage.Stage (ConstantClosure p) Z.A) K]
  [IsFractionRing (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [CharP K p]
  [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
  [Algebra.FiniteType ℤ S]
  [Algebra.FinitePresentation (ConstantClosure p) (MixedCommonImage.Stage (ConstantClosure p) Z.A)]

/-- The fixed seed has one endpoint and `d` retained coordinates. When the retained tuple
is empty, the condition on the constant coefficient of the cubic supplies the smooth open. -/
theorem prepare_geometric_all_ranks {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R] [Algebra R G] [Module.Finite R G]
    [Module.Flat R G] {ρ : Type*} [Fintype ρ] (a : ρ → S)
    (ha : Algebra.adjoin ℤ (Set.range a) = ⊤) (request : Tags Z.A → Requests Z)
    (v : HeightOneSpectrum V)
    (hpole : 0 < (v.valuation K (algebraMap G K (geometricEndpoint Z))).log)
    (hold : ∀ q : PrimeSpectrum G, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω q.asIdeal)
    (fixed : MvPolynomial (Fin (d+1)) Ω →ₐ[Ω] G) (hinj : Function.Injective fixed)
    (hprojection : Module.Finite (Algebra.adjoin Ω
      (insert (geometricEndpoint Z) (Set.range (geometricRetained Z u)))) G) :
    ∃ B : Prepared Z u, B.request = request B.T ∧ B.J = baseLabels a ha Z B.request ∧
      geometricReady (K := K) Z u B v := by
  cases d with
  | zero =>
    apply prepare_geometric_curve (R := R) (K := K) Z u a ha request v hpole hold
    intro hf
    let : Module.Finite Ω (MvPolynomial (Fin 1) Ω) :=
      Module.Finite.of_injective fixed.toLinearMap hinj
    exact MvPolynomial.transcendental_X Ω (0 : Fin 1)
      (Algebra.IsIntegral.isIntegral (MvPolynomial.X (0 : Fin 1))).isAlgebraic
  | succ d =>
    exact prepare_geometric (R := R) (K := K) Z u a ha request v hpole hold fixed hinj hprojection

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
