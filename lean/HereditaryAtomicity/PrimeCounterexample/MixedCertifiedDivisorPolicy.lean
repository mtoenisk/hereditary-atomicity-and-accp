import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedDivisorRound
import HereditaryAtomicity.PrimeCounterexample.MixedRegularPolicy
import HereditaryAtomicity.PrimeCounterexample.MixedCertifiedHalves

/-! # Protection and bounded ordinary factors for all rounds of one certified trajectory -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedDivisorMarking MixedCommonImage MixedPrincipalSize
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
    (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
local notation "Ω" => ConstantClosure p
local notation "T" => Seed (Fin (s+1)) (ZMod p)
variable (z : (Seed (Fin (s+1)) (ZMod p)))

def divisorMarks (i : ℕ) (Z : State p S i) (v : F.WitnessWithConstants u Z) : Finset (Z.A →+* Ω) :=
  F.protectingPoints Z u v.toGeometry z

local notation "policy" => F.regularPolicy u a ha (F.divisorMarks u z)
variable (V : CertifiedRun (F.regularPolicy u a ha (F.divisorMarks u z)))

/-- Each actual selected round has its own protected divisor fibers and bounded
ordinary factorization, also when a balanced refinement follows. -/
theorem certified_ordinary_factors (i : ℕ) :
    boundedOrdinaryFactors F (V.state i) u (V.witness i).toGeometry z (V.round i).chosen
      (V.ordinaryWitness i).toGeometry := by
  refine selected_ordinary_descent F (V.state i) u (V.witness i).toGeometry z (V.round i).chosen a ha
    ?_ (V.round i).list_eq ?_ (V.ordinaryWitness i).toGeometry
  · rw [V.requested i]
    exact le_rfl
  rw [V.open_eq i]
  exact (V.ready i).choose_spec.2

/-- Retention of the original hypersurface's reducedness at every completed
and ordinary stage. At a balanced round it suffices to preserve the one
fixed seed radical; at an idle round this is equality. -/
theorem certified_seed_radical (hz : z ≠ 0)
    (initial : IsRadical (F.primePolynomialMap (V.state 0) z))
    (refineRadical : ∀ i : ℕ, IsRadical (F.primePolynomialMap (V.round i).chosen.next z) →
      IsRadical (F.primePolynomialMap (V.state (i+1)) z)) (i : ℕ) :
    IsRadical (F.primePolynomialMap (V.state i) z) ∧ IsRadical (F.primePolynomialMap (V.round i).chosen.next z) := by
  have pass (j : ℕ) (hj : IsRadical (F.primePolynomialMap (V.state j) z)) :
      IsRadical (F.primePolynomialMap (V.round j).chosen.next z) :=
    (F.certified_ordinary_factors u a ha z V j).2.1 hz hj
  induction i with
  | zero => exact ⟨initial,pass 0 initial⟩
  | succ i h => exact ⟨refineRadical i h.2,pass _ (refineRadical i h.2)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
