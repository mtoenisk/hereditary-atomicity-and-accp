import HereditaryAtomicity.PrimeCounterexample.StepanovPointBound
import HereditaryAtomicity.PrimeCounterexample.StepanovDeckResidue

/-! # A single square-root estimate for all deck transformations

A geometric point of the integral affine model is counted when applying the
deck transformation to its coordinates is the same as raising their values to
the given Frobenius power. The same curve constant works for every deck
transformation and every sufficiently large square Frobenius power.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

open FunctionField FunctionField.Chart IsDedekindDomain StepanovPlaces
open scoped Polynomial RatFunc

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance stepanovTwistedPointsRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Frobenius-twisted points of the finite integral chart. -/
def twistedPoints (Ω : Type*) [Field Ω] [Algebra k Ω] (σ : K ≃ₐ[k⟮X⟯] K) (Q : ℕ) :
    Set (ringOfIntegers k K →ₐ[k] Ω) :=
  {f | ∀ a, f ((σ.restrictScalars k[X]).mapIntegralClosure a) = f a ^ Q}

/-- All twists of one affine curve use the same numerical constant. -/
theorem exists_twisted_point_bound (p : ℕ) [Fact p.Prime] [CharP K p]
    (P₀ : PlaceA k K) (h₀ : placeDegree k K P₀ = 1) :
    ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
      ∀ (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (σ : K ≃ₐ[k⟮X⟯] K),
      let S := twistedPoints k K Ω σ (p^e*p^e)
      S.Finite ∧ S.ncard ≤ p^e*p^e + (2*g+1)*p^e := by
  classical
  obtain ⟨g, H⟩ := BombieriStepanov.exists_semilinear_place_bound k K p
  refine ⟨g, ?_⟩
  intro e he Ω _ _ _ σ S
  let b := p^e*p^e + (2*g+1)*p^e
  have hb (T : Finset (ringOfIntegers k K →ₐ[k] Ω)) (hT : (T : Set _) ⊆ S) : T.card ≤ b := by
    let U := T.image (finitePlace k K)
    have h := H e he P₀ (StepanovDeck.placeEquiv k K σ P₀) h₀
      ((StepanovDeck.placeEquiv_degree k K σ P₀).trans h₀) σ
      (fun n _ hy => StepanovDeck.map_poleSpace k K σ P₀ n hy)
      (U.erase P₀) (Finset.notMem_erase _ _) (by
        intro P hP n y hy
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem
        exact StepanovDeck.one_le_order_deck_sub_pow k K σ
          (pointPrime (ringOfIntegers_transcendental k K) f) f.toRingHom rfl _
          (hT hf) (hy.2 _ hne))
    apply (affine_card_le_places k K T).trans (le_trans _ h)
    change ∑ P ∈ U, placeDegree k K P ≤ ∑ P ∈ U.erase P₀, placeDegree k K P + 1
    by_cases hm : P₀ ∈ U
    · rw [← Finset.add_sum_erase U (placeDegree k K) hm, h₀, Nat.add_comm]
    · rw [Finset.erase_eq_of_notMem hm]
      omega
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (b+1)
    have := hb T hT
    omega
  refine ⟨hS, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS]
  exact hb hS.toFinset (by simp)

end HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints
