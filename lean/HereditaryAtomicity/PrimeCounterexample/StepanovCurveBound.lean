import HereditaryAtomicity.PrimeCounterexample.StepanovUpperBound
import HereditaryAtomicity.PrimeCounterexample.StepanovPlaces
import HereditaryAtomicity.PrimeCounterexample.StepanovFrobenius
import HereditaryAtomicity.PrimeCounterexample.StepanovPoleSpace

/-! # The Bombieri–Stepanov upper bound on an actual function field

The curve is given by a finite separable extension of a rational function
field over a finite field. A single constant works on this presentation for
every square extension-field cardinality and every rational base place.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BombieriStepanov

open FunctionField FunctionField.Chart StepanovPlaces
open scoped Polynomial RatFunc

noncomputable section
variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance stepanovCurveBoundRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Bound a set of places satisfying a twisted Frobenius congruence. The degree
formula and lower bound for pole-space dimensions come from the actual curve. -/
theorem exists_semilinear_place_bound (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
      ∀ (P₀ P₁ : PlaceA k K), placeDegree k K P₀ = 1 → placeDegree k K P₁ = 1 →
      ∀ σ : K → K, (∀ n y, y ∈ poleSpace (placeOrder k K) P₀ n →
        σ y ∈ poleSpace (placeOrder k K) P₁ n) →
      ∀ S : Finset (PlaceA k K), P₀ ∉ S →
      (∀ P ∈ S, ∀ n y, y ∈ poleSpace (placeOrder k K) P₀ n →
        1 ≤ placeOrder k K P (σ y - y ^ (p^e*p^e))) →
      ∑ P ∈ S, placeDegree k K P + 1 ≤ p^e*p^e + (2*g+1)*p^e := by
  obtain ⟨g, hRR⟩ := exists_bound_poleSpace k K
  refine ⟨g, ?_⟩
  intro e he P₀ P₁ h₀ h₁ σ hσ S hS hc
  exact sum_deg_add_one_le p e (hasDegreeFormula k K) h₀ h₁ (isResidueRational k K P₀ h₀)
    g (hRR P₀ h₀) he σ hσ S hS hc

/-- The ordinary point bound includes every finite or infinite place whose
degree divides the extension degree. There is no genus or Riemann–Roch input. -/
theorem exists_weighted_place_bound (p : ℕ) [Fact p.Prime] [CharP K p]
    (P₀ : PlaceA k K) (h₀ : placeDegree k K P₀ = 1) :
    ∃ g : ℕ, ∀ e ν : ℕ, Fintype.card k ^ ν = p^e*p^e → g^2 + 3*g + 1 < p^e →
      ∀ S : Finset (PlaceA k K), (∀ P ∈ S, placeDegree k K P ∣ ν) →
      ∑ P ∈ S, placeDegree k K P ≤ p^e*p^e + (2*g+1)*p^e := by
  classical
  obtain ⟨g, H⟩ := exists_semilinear_place_bound k K p
  refine ⟨g, ?_⟩
  intro e ν hcard he S hdeg
  have h := H e he P₀ P₀ h₀ h₀ id (fun _ _ h => h)
    (S.erase P₀) (Finset.notMem_erase _ _) (by
      intro P hP n y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
      rw [← hcard]
      exact one_le_placeOrder_sub_pow k K P ν (hdeg P hmem) (hy.2 P hne))
  apply le_trans _ h
  by_cases hm : P₀ ∈ S
  · rw [← Finset.add_sum_erase S (placeDegree k K) hm, h₀, Nat.add_comm]
  · rw [Finset.erase_eq_of_notMem hm]
    omega

end
end HereditaryAtomicity.PrimeCounterexample.BombieriStepanov
