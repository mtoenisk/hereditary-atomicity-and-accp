import HereditaryAtomicity.PrimeCounterexample.MixedZeroTransverseOpen
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricPreparation

/-! # Preparing the ordinary curve round in the mixed construction -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open Polynomial IsDedekindDomain MixedRoundPreparation MixedOrdinarySuccessor
open scoped Polynomial WithZero Classical MixedPrimeAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {i : ℕ} (Z : State p S i) (u : Fin 0 → S)
local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A

variable {V K : Type*} [Field K] [Algebra (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [IsFractionRing (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [CharP K p]
  [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
  [Algebra.FiniteType ℤ S] [Algebra.FinitePresentation (ConstantClosure p) (MixedCommonImage.Stage (ConstantClosure p) Z.A)]

/-- The empty transverse tuple gives an actual tagged preparation and a
normality open, with the same arithmetic margins as in higher dimensions. -/
theorem prepare_geometric_curve {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [Algebra R G] [Module.Finite R G] [Module.Flat R G]
    {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (request : Tags Z.A → Requests Z) (v : HeightOneSpectrum V)
    (hpole : 0 < (v.valuation K (algebraMap G K (geometricEndpoint Z))).log)
    (hold : ∀ q : PrimeSpectrum G, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω q.asIdeal)
    (hinf : ¬ Module.Finite Ω G) :
    ∃ B : Prepared Z u, B.request = request B.T ∧ B.J = baseLabels a ha Z B.request ∧
      geometricReady (K := K) Z u B v := by
  let : Algebra.FiniteType ℤ Z.A := finiteType_of_inclusion Z.inc Z.finiteA
  obtain ⟨T⟩ := exists_tags Z.A
  obtain ⟨θ,hθ⟩ := fresh Z
  let req := request T
  let N := 8*(req.generatorBound+1)
  let D := geometricData Z u T θ N 0 0
  let J := baseLabels a ha Z req
  have hN : 0 < D.N := by change 0 < 8*(req.generatorBound+1); omega
  have hgen : 8*req.generatorBound ≤ D.N := by change 8*_ ≤ 8*(req.generatorBound+1); omega
  let Good (m n : ℕ) := let D' := D.withExponents m n
    D'.Admissible p ∧ D'.Boundary (k := Ω) (K := K) v ∧
      ∃ H : MixedIncidence.Parameters Ω, H ≠ 0 ∧ ∀ c : Fin 4 → Ω, MvPolynomial.eval c H ≠ 0 →
        D'.NormalStep (K := K) v c
  have chooseExponents : ∀ l : ℕ, ∃ m, l < m ∧ ∀ b loss : ℕ,
      ∃ n, b < n ∧ loss*m < m+n ∧ (¬ p ∣ m) ∧ (m+n).Prime ∧ m+n ≠ p ∧ Good m n := by
    intro l
    obtain ⟨m,hm,hnext⟩ := D.exists_boundary_exponents (Fact.out : p.Prime) v hN
      (show Function.Injective D.slot from Subtype.val_injective)
      (fun j => Nat.zero_lt_of_lt (T.positive j j.property)) hpole
      (Data.valuation_constants_le_one (ZMod p) ((algebraMap G K).comp (algebraMap Ω G))
        (v.valuation K)) l
    refine ⟨m,hm,fun b loss => ?_⟩
    obtain ⟨n,hn,hl,adm,side⟩ := hnext b loss
    let D' := D.withExponents m n
    have he : D'.e ≠ 0 := fun h => Z.nonzero (congrArg Subtype.val h)
    have hb : D'.b = 0 := by simp [D',D,Data.withExponents,geometricData,MixedOrdinary.transverse]
    have htags : Algebra.adjoin Ω (Set.range D'.tag) = ⊤ := geometricTags_generate Z u T θ N m n
    obtain ⟨H,hH,ensures⟩ := D'.exists_zero_transverse_normal_open (S := R) v side Fact.out
      adm he hb hinf hold htags
    exact ⟨n,hn,hl,adm.tame,adm.prime,adm.ne_char.symm,adm,side,H,hH,fun c hc => (ensures c hc).2⟩
  obtain ⟨W,hWN,hW⟩ := exists_weights_with p i req.generatorBound T.height req.endpointPole
    (coordDegree Z T J) (priorPeak Z) req.extraDegree D.N hN hgen Good chooseExponents
  refine ⟨⟨req,T,J,θ,hθ,W⟩,rfl,rfl,?_⟩
  have eq : geometricData Z u T θ W.N W.m W.n = D.withExponents W.m W.n := by
    rw [hWN]
    rfl
  change (geometricData Z u T θ W.N W.m W.n).Admissible p ∧
    (geometricData Z u T θ W.N W.m W.n).Boundary (k := Ω) (K := K) v ∧
      ∃ H : MixedIncidence.Parameters Ω, H ≠ 0 ∧ ∀ c, MvPolynomial.eval c H ≠ 0 →
        (geometricData Z u T θ W.N W.m W.n).NormalStep (K := K) v c
  rw [eq]
  exact hW

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
