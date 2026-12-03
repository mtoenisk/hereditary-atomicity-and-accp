import HereditaryAtomicity.PrimeCounterexample.MixedFixedSeedOrdinaryDivisors
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeedRadicals
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricHistory

/-! # Both protected seed divisors on the same alternating history -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedDivisorDegree MixedDivisorMarking
open scoped MixedPrimeAlgebra Classical

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] {S : Subring U} [Algebra.FiniteType ℤ S]
    (F : FixedSeed p S s) (u : Fin s → S) {ρ : Type*} [Fintype ρ]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
local notation "Ω" => ConstantClosure p
local notation "R₀" => Seed (Fin (s+1)) Ω
local notation "T" => Seed (Fin (s+1)) (ZMod p)

def seedForm (b : Bool) : Seed (Fin (s+1)) (ZMod p) := MvPolynomial.X 0 - MvPolynomial.C (if b then 1 else 0)

theorem seedForm_nonzero (b : Bool) : seedForm (p := p) (s := s) b ≠ 0 :=
  fun e => by
    have deg : (seedForm (p := p) (s := s) b).totalDegree = 1 := by
      rw [seedForm,sub_eq_add_neg,← map_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
      · exact MvPolynomial.totalDegree_X _
      · cases b <;> simp
    simp [e] at deg

def twoMarks (i : ℕ) (Z : MixedAdaptiveTower.State p S i) (v : F.Witness Z u) : Finset (Z.A →+* Ω) :=
  F.protectingPoints Z u v (seedForm false) ∪ F.protectingPoints Z u v (seedForm true)

variable (V : History u (geometricEligible F u))
local notation "step" => StepGeometry F u a ha (twoMarks F u) V

/-- Divisor estimates on both marked lists are witnessed by the one cubic
chosen after interpolation on their finite union. -/
theorem two_factors (i : ℕ) (W : step i) (b : Bool) :
    F.boundedOrdinaryFactors (V.beforeOrdinary i) u W.prepared (seedForm b) (V.choice i).chosen W.ordinary := by
  apply F.selected_ordinary_descent _ u W.prepared (seedForm b) _ a ha _ W.labels W.open_cubic W.ordinary
  apply Finset.Subset.trans _ W.requested
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- A balanced preparation preserves each old seed divisor by étaleness.
The selected cubic then preserves it by the corresponding registered points. -/
theorem seed_radicals (W : ∀ i, step i) (b : Bool)
    (initial : IsRadical (F.primePolynomialMap (V.stage 0).toBase (seedForm b))) :
    ∀ i, IsRadical (F.primePolynomialMap (V.stage i).toBase (seedForm b)) := by
  intro i
  induction i with
  | zero => exact initial
  | succ i ih =>
    have hp := preparation_seed_radical F u (V.stage i) (V.choice i) (W i).old (W i).refinement (seedForm b) ih
    have hf := two_factors F u a ha V i (W i) b
    rw [V.next_eq i]
    exact hf.2.1 (seedForm_nonzero b) hp

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive
