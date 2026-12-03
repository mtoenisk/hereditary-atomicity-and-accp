import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAssembly

/-! # The common-divisor floor on the alternating tower

After dividing both endpoint powers, each colour has a surviving entry.
Continuing its point along that colour's endpoint and taking a ratio-zero
lift excludes that ratio from the common divisors of the residual tuple.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open CharTwoCounterexample Factorization

variable {D k k₀ F : Type*} [CommRing D] [IsDomain D] [Field k] [Algebra k D]
variable [Field k₀] [Field F] [IsAlgClosed F] [Algebra k₀ F]
variable (A : ℕ → Subring D) (hA : Monotone A)
    (e : (i : ℕ) → Bool → A i) (y : ∀ i, A (i+1)) (colour : ℕ → Bool)

/-- The two lifts at the active colour and ordinary lying-over at the
retained colour suffice to rule out each late ratio for a member surviving
on its colour. The coefficient field of the finite stages can differ from
the final field used for ratio blocks. -/
theorem not_dvd_of_surviving_colour [∀ i, Algebra k₀ (A i)] [∀ i, Algebra.FiniteType k₀ (A i)]
    (hint : ∀ i, (A i).subtype.IsIntegral)
    (hretain : ∀ i b, b ≠ colour i → (e (i+1) b : D) = e i b)
    (hactive : ∀ i (P : A i →+* F), P (e i (colour i)) = 0 →
      ∃ Q : A (i+1) →+* F, Q.comp (Subring.inclusion (hA (Nat.le_succ i))) = P ∧
        Q (e (i+1) (colour i)) = 0)
    (hzero : ∀ i (P : A i →+* F), P (e i (colour i)) = 0 →
      ∃ Q : A (i+1) →+* F, Q.comp (Subring.inclusion (hA (Nat.le_succ i))) = P ∧ Q (y i) = 0)
    {j i : ℕ} (hji : j ≤ i) (q : A j) (hred : IsRadical (e j (colour i)))
    (hq : ¬ e j (colour i) ∣ q) : ¬ (y i : D) ∣ (q : D) := by
  obtain ⟨P, hPe, hPq⟩ := DivisorCutoff.exists_surviving_point_of_not_dvd (k' := k₀) (F := F) hred hq
  have hcont (b : Bool) (n : ℕ) (P : A n →+* F) (h : P (e n b) = 0) :
      ∃ Q : A (n+1) →+* F, Q.comp (Subring.inclusion (hA (Nat.le_succ n))) = P ∧
        Q (e (n+1) b) = 0 := by
    by_cases hb : b = colour n
    · subst b
      exact hactive n P h
    obtain ⟨U, hU⟩ := exists_extend_geometric_point_of_isIntegral (A n).subtype
      Subtype.val_injective (hint n) P
    refine ⟨U.comp (A (n+1)).subtype, hU, ?_⟩
    exact (congrArg U (hretain n b hb)).trans ((RingHom.congr_fun hU (e n b)).trans h)
  obtain ⟨Q, hQ, hQy⟩ := exists_zero_ratio_point hA (fun n => e n (colour i))
    (hcont _) hji P hPe (y i) (hzero i)
  obtain ⟨U, hU⟩ := exists_extend_geometric_point_of_isIntegral (A (i+1)).subtype
    Subtype.val_injective (hint _) Q
  have hy : U (y i) = 0 := (RingHom.congr_fun hU (y i)).trans hQy
  have hqU : U (q : D) = P q := (RingHom.congr_fun hU
    (Subring.inclusion (hA (hji.trans (Nat.le_succ i))) q)).trans (RingHom.congr_fun hQ q)
  rintro ⟨d, hd⟩
  exact hPq (hqU.symm.trans (by rw [hd, map_mul, hy, zero_mul]))

/-- All of the residual tuple's common nonunit divisors have positive
uniform cost once late ratios miss their respective surviving members. -/
theorem residual_floor_of_surviving_colours
    (L : NonnegativeAdditiveLength D)
    (hsize : ∀ x : D, x ≠ 0 → ¬ IsUnit x → 0 < L.degree x)
    (hy : ∀ i, 0 < L.degree (y i : D))
    (hsmall : ∀ f : D, f ≠ 0 → 0 < L.degree f →
      HasSmallBlockDivisors L k (fun i => (y i : D)) f)
    (hmiss : ∀ {j i : ℕ}, j ≤ i → ∀ q : A j, ¬ e j (colour i) ∣ q → ¬ (y i : D) ∣ (q : D))
    (j : ℕ) (s : Finset (A j)) (hs : ∀ b, ∃ q ∈ s, ¬ e j b ∣ q)
    (hn : ∀ q ∈ s, q ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : D, (∀ q ∈ s, d ∣ (q : D)) →
      ¬ IsUnit d → L.degree d < 1 → δ ≤ L.degree d := by
  obtain ⟨w, hw, _⟩ := hs false
  have hw0 : (w : D) ≠ 0 := fun h => hn w hw (Subtype.ext h)
  by_cases hu : IsUnit (w : D)
  · exact ⟨1, zero_lt_one, fun d hd hnu _ => (hnu (isUnit_of_dvd_unit (hd w hw) hu)).elim⟩
  let v : Set D := (A j).subtype '' (s : Set (A j))
  have hav : ∀ i ≥ j, ∃ x ∈ v, ¬ (y i : D) ∣ x := by
    intro i hji
    obtain ⟨q, hq, hqe⟩ := hs (colour i)
    exact ⟨q, ⟨q, hq, rfl⟩, hmiss hji q hqe⟩
  obtain ⟨δ, hδ, hcost⟩ := common_floor_of_smallBlocks_of_eventually_not_dvd L _ hy v
    (show (w : D) ∈ v from ⟨w, hw, rfl⟩) hw0 (hsmall _ hw0 (hsize _ hw0 hu)) ⟨j, hav⟩
  refine ⟨δ, hδ, fun d hd hnu _ => hcost d ?_ (hsize d (ne_zero_of_dvd_ne_zero hw0 (hd _ hw)) hnu)⟩
  rintro x ⟨q, hq, rfl⟩
  exact hd _ hq

end HereditaryAtomicity.PrimeCounterexample
