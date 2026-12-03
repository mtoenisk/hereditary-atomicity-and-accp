import HereditaryAtomicity.PrimeCounterexample.StepanovBasic
import HereditaryAtomicity.PrimeCounterexample.StepanovValuation
import HereditaryAtomicity.ThirdParty.RiemannRoch.Genus.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Counting sections with poles at one rational place

The bounded defect of the separating polynomial chart gives one lower bound
for the dimensions of the spaces at every degree-one place, for every pole
order. The bound remains valid when the chosen constants form a proper
subfield of the full constant field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BombieriStepanov

open FunctionField FunctionField.Chart StepanovPlaces
open scoped Polynomial RatFunc WithZero

noncomputable section

variable (k K : Type*) [Field k] [Field K] [Algebra k K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

/-- All the one-place Riemann–Roch spaces have the expected lower bound,
with a single error term from the degrees of the poles of a field basis. -/
theorem exists_bound_rational_place_sections [Finite k] :
    ∃ g : ℕ, ∀ (P : PlaceA k K), placeDegree k K P = 1 → ∀ o : ℕ,
      Nat.card k ^ (o + 1 - g) ≤ Nat.card (RRspace k K (Finsupp.single P (o : ℤ))) := by
  classical
  let b := Module.finBasis k⟮X⟯ K
  let c := deg k K (basisPoleBound k K b) + 1 - Module.finrank k⟮X⟯ K
  refine ⟨c.toNat, fun P hP o => ?_⟩
  let D := Finsupp.single P (o : ℤ)
  have hdeg : deg k K D = o := by simp [D, deg_single, hP]
  have h := defect_le_chart_family k K D
  change deg k K D + 1 - (ell k K D : ℤ) ≤ c at h
  have hle : o + 1 - c.toNat ≤ ell k K D := by
    rw [hdeg] at h
    have := Int.self_le_toNat c
    omega
  rw [Module.natCard_eq_pow_finrank (K := k) (V := RRspace k K D)]
  exact Nat.pow_le_pow_right Nat.card_pos hle

omit [Algebra k K] [IsScalarTower k k[X] K] in
private theorem order_bound_iff (P : PlaceA k K) (f : K) (d : ℤ) :
    ((-d : ℤ) : WithTop ℤ) ≤ placeOrder k K P f ↔
      placeValuation k K P f ≤ WithZero.exp d := by
  change ((-d : ℤ) : WithTop ℤ) ≤ vanishingOrder _ ↔ _
  have h : vanishingOrder (WithZero.exp d) = ((-d : ℤ) : WithTop ℤ) := by
    simp [vanishingOrder]
  rw [← h, vanishingOrder_le_iff]

/-- The additive one-pole space is exactly the space of sections of the divisor
with the same pole allowance. This also includes the zero section. -/
theorem poleSpace_eq_RRspace (P : PlaceA k K) (o : ℕ) :
    poleSpace (placeOrder k K) P o = (RRspace k K (Finsupp.single P (o : ℤ)) : Set K) := by
  classical
  ext f
  change (_ ∧ _) ↔ memRRspace k K (Finsupp.single P (o : ℤ)) f
  constructor
  · rintro ⟨hf,hrest⟩ Q
    by_cases h : Q = P
    · subst Q
      simpa using (order_bound_iff k K P f o).mp hf
    · simpa [h, Ne.symm h] using (order_bound_iff k K Q f 0).mp
        (by simpa using hrest Q h)
  · intro hf
    refine ⟨(order_bound_iff k K P f o).mpr (by simpa using hf P), ?_⟩
    intro Q h
    have hz := (order_bound_iff k K Q f 0).mpr (by simpa [h, Ne.symm h] using hf Q)
    simpa using hz

/-- A single pole-space bound for every rational place of the actual function
field and every nonnegative pole allowance. -/
theorem exists_bound_poleSpace [Fintype k] :
    ∃ g : ℕ, ∀ (P : PlaceA k K), placeDegree k K P = 1 → ∀ o : ℕ,
      Fintype.card k ^ (o + 1 - g) ≤ Nat.card (poleSpace (placeOrder k K) P o) := by
  obtain ⟨g, hg⟩ := exists_bound_rational_place_sections k K
  refine ⟨g, fun P hP o => ?_⟩
  rw [poleSpace_eq_RRspace, ← Nat.card_eq_fintype_card]
  exact hg P hP o

end
end HereditaryAtomicity.PrimeCounterexample.BombieriStepanov
